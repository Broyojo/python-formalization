import PyLean.CoreLibs.Gkw.FastLaws
import PyLean.CoreLibs.Gkw.Proofs

/-! The laws of the functions with a parser hold, and they admit no other answer. -/

namespace PyLean.CoreLibs.Gkw

open PyLean.CoreLibs.Gta

variable {O S : Type}

/-! ### parse_format() -/

theorem fold2 {A B C D P Q : Prop} (h1 : A ↔ C) (h2 : B ↔ D) (h : P ↔ (A ∧ B)) (h' : Q ↔ (C ∧ D)) : P ↔ Q := by rw [h, h', h1, h2]
section
variable (format : T) (total npos : Nat) (y : Option (Option T × Option T × Nat × Nat) × St O S)
/-- parse_format() behind the loop -/
def closing : Option (T × Option Nat × Option Nat) × St O S → Option (Option T × Option T × Nat × Nat) × St O S
  | (none, s) => (none, s)
  | (some (f, min, max), s) => if isEnd f = false ∧ f.headD '\x00' ≠ '|' ∧ f.headD '\x00' ≠ '$' then (none, moreUnits_ f s) else (some (nameOf format, messageOf format, minOr total min, minOr total max), s)
theorem left_iff (f : T) : (Ended f = false ∧ f.head? ∉ [some '|', some '$']) ↔ (isEnd f = false ∧ f.headD '\x00' ≠ '|' ∧ f.headD '\x00' ≠ '$') := by
  rw [ended_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, head_iff _ _ (show '|' ≠ '\x00' by decide), head_iff _ _ (show '$' ≠ '\x00' by decide), ne_eq]
theorem format_iff : ∀ (n i : Nat) (f : T) (min max : Option Nat) (s : St O S), FormatFrom format total npos y n i f min max s ↔ y = closing format total (formatLoop_ total npos n i f min max s) := by
  intro n
  induction n with
  | zero =>
    intro i f min max s
    unfold FormatFrom
    simp only [left_iff]
    refine (branch (y = ·) _ _ Iff.rfl (fun _ => Iff.rfl) (fun _ => ?_)).trans Iff.rfl
    cases min <;> cases max <;> exact Iff.rfl
  | succ n ih =>
    intro i f min max s
    have unit : ∀ (f : T) (min max : Option Nat), ((Ended f = true → y = (none, s.format "SystemError" (cs "More keyword list entries (" ++ nat total ++ cs ") than format specifiers (" ++ nat i ++ cs ")"))) ∧ (Ended f = false →
        (∀ m, fns.skip (O := O) f [] = .error m → y = (none, s.format "SystemError" (cs m ++ cs ": '" ++ f ++ cs "'"))) ∧ ∀ g va, fns.skip (O := O) f [] = .ok (g, va) → FormatFrom format total npos y n (i + 1) g min max s)) ↔
        y = closing format total (if isEnd f = true then (none, moreKeys_ total i s) else match skip_ (O := O) f [] with | .error m => (none, skipErr_ m f s) | .ok (f, _) => formatLoop_ total npos n (i + 1) f min max s) := fun f min max => by
      rw [ended_eq]
      refine branch (fun r => y = closing format total r) _ _ (by simp) (fun _ => Iff.rfl) (fun _ => ?_)
      rw [show fns.skip (O := O) f [] = skip_ f [] from rfl]
      rcases skip_ (O := O) f [] with m | ⟨g, va⟩
      · exact ⟨fun h => h.1 _ rfl, fun h => ⟨fun m' q => (by cases q; exact h), fun g va q => (by cases q)⟩⟩
      · exact (⟨fun h => h.2 _ _ rfl, fun h => ⟨fun m' q => (by cases q), fun g va q => (by cases q; exact h)⟩⟩ : _ ↔ _).trans (ih _ _ _ _ _)
    unfold FormatFrom formatLoop_
    simp only [unit, ne_eq, head_iff _ '|' (show '|' ≠ '\x00' by decide), head_iff _ '$' (show '$' ≠ '\x00' by decide)]
    have dd : ('$' = '|') = False := eq_false (by decide)
    by_cases b : f.headD '\x00' = '|'
    · rcases min with _ | m
      · rcases max with _ | m
        · by_cases d : f.tail.headD '\x00' = '$'
          · by_cases p : i < npos
            · simp only [b, d, dd, p, true_and, false_and, and_true, and_false, if_true, if_false, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, reduceCtorEq, implies_true]
              exact ⟨fun h => h.1, fun h => ⟨h, fun q => absurd p (by omega)⟩⟩
            · simp only [b, d, dd, p, true_and, false_and, and_true, and_false, if_true, if_false, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, reduceCtorEq, implies_true]
              exact ⟨fun h => h (by omega), fun h _ => h⟩
          · simp only [b, d, dd, true_and, false_and, and_true, and_false, if_true, if_false, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, reduceCtorEq, implies_true]; exact Iff.rfl
        · simp only [b, true_and, false_and, and_true, and_false, if_true, if_false, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, reduceCtorEq, implies_true]; exact Iff.rfl
      · simp only [b, true_and, false_and, and_true, and_false, if_true, if_false, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, reduceCtorEq, implies_true]; exact Iff.rfl
    · by_cases d : f.headD '\x00' = '$'
      · rcases max with _ | m
        · by_cases p : i < npos
          · simp only [b, d, dd, p, true_and, false_and, and_true, and_false, if_true, if_false, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, reduceCtorEq, implies_true]
            exact ⟨fun h => h.1, fun h => ⟨h, fun q => absurd p (by omega)⟩⟩
          · simp only [b, d, dd, p, true_and, false_and, and_true, and_false, if_true, if_false, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, reduceCtorEq, implies_true]
            exact ⟨fun h => h (by omega), fun h _ => h⟩
        · simp only [b, d, dd, true_and, false_and, and_true, and_false, if_true, if_false, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, reduceCtorEq, implies_true]; exact Iff.rfl
      · simp only [b, d, dd, true_and, false_and, and_true, and_false, if_true, if_false, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, reduceCtorEq, implies_true]; exact Iff.rfl
end
theorem parseFormat_eq (format : T) (total npos : Nat) (s : St O S) : parseFormat_ format total npos s = closing format total (formatLoop_ total npos total 0 format none none s) := by
  unfold parseFormat_; rw [names_eq]; rcases formatLoop_ total npos total 0 format none none s with ⟨_ | ⟨f, min, max⟩, s'⟩ <;> rfl

/-! ### parser_init(), parser_clear() and _PyArg_Fini() -/

section
variable (W : World O S)
/-- _parser_init() behind parse_format() -/
def ready_ (p : Nat) (R : Reg O) (m : Option T × Option T × Nat × Nat) (s : St O S) : Bool × St O S × Reg O :=
  let x := R.get p
  let fin (t : O) (owned : Bool) (s : St O S) : Bool × St O S × Reg O :=
    (true, s, { R.put p { x with pos := posOf x.keywords, fname := m.1, custom := m.2.1, min := m.2.2.1, max := m.2.2.2, kwtuple := some t, owned := owned, next := R.head, once := true } with head := some p })
  match x.kwtuple with
  | some t => fin t false s
  | none =>
    if W.isMain s = true then match newKwtuple_ W x.keywords x.keywords.length (posOf x.keywords) s with
      | (none, s) => (false, s, R)
      | (some t, s) => fin t true s
    else if W.newThread s = false then (false, s, R)
    else match newKwtuple_ W x.keywords x.keywords.length (posOf x.keywords) (W.swap true { s with cur := none }) with
      | (none, s') => (false, { W.swap false s' with cur := s.cur }, R)
      | (some t, s') => fin t true { W.swap false s' with cur := s.cur }
theorem ready_iff (p : Nat) (R : Reg O) (m : Option T × Option T × Nat × Nat) (s' : St O S) (y : Bool × St O S × Reg O) :
    ((∀ t, (R.get p).kwtuple = some t → Made p s' R y (posOf (R.get p).keywords) m t false) ∧ ((R.get p).kwtuple = none →
        (W.isMain s' = true → ∀ t s2, fns.kwtuple W (R.get p).keywords (R.get p).keywords.length (posOf (R.get p).keywords) s' = (t, s2) → (t = none → y = (false, s2, R)) ∧ ∀ t', t = some t' → Made p s2 R y (posOf (R.get p).keywords) m t' true) ∧
        (W.isMain s' = false → (W.newThread s' = false → y = (false, s', R)) ∧ (W.newThread s' = true →
          ∀ t s2, fns.kwtuple W (R.get p).keywords (R.get p).keywords.length (posOf (R.get p).keywords) (W.swap true { s' with cur := none }) = (t, s2) →
            (t = none → y = (false, { W.swap false s2 with cur := s'.cur }, R)) ∧ ∀ t', t = some t' → Made p { W.swap false s2 with cur := s'.cur } R y (posOf (R.get p).keywords) m t' true)))) ↔ y = ready_ W p R m s' := by
  unfold ready_
  rw [show fns.kwtuple W = newKwtuple_ W from rfl]
  simp only [opt_iff]
  rcases (R.get p).kwtuple with _ | t
  · refine Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun t c => (by cases c), fun _ => q⟩⟩ ?_
    refine branch (y = ·) _ _ (by simp) (fun _ => ?_) (fun _ => ?_)
    · rcases newKwtuple_ W (R.get p).keywords (R.get p).keywords.length (posOf (R.get p).keywords) s' with ⟨_ | t, s2⟩ <;> exact Iff.rfl
    · refine branch (y = ·) _ _ (by simp) (fun _ => Iff.rfl) (fun _ => ?_)
      rcases newKwtuple_ W (R.get p).keywords (R.get p).keywords.length (posOf (R.get p).keywords) (W.swap true { s' with cur := none }) with ⟨_ | t, s2⟩ <;> exact Iff.rfl
  · exact ⟨fun q => q.1 _ rfl, fun q => ⟨fun t c => (by cases c; exact q), fun c => (by cases c)⟩⟩
theorem init1_iff (p : Nat) (s : St O S) (R : Reg O) (y : Bool × St O S × Reg O) : InitAt W p s R y ↔ y = parserInit1_ W p s R := by
  unfold InitAt
  have hp : (R.get p).keywords.length - ((R.get p).keywords.dropWhile (· = [])).length = posOf (R.get p).keywords := by have := take_drop_len (R.get p).keywords; unfold posOf; omega
  have m1 : parserInit1_ W p s R = if [] ∈ (R.get p).keywords.dropWhile (· = []) then (false, sys "Empty keyword parameter name" s, R) else
      match (match (R.get p).format with | some f => parseFormat_ f (R.get p).keywords.length (posOf (R.get p).keywords) s | none => (some ((R.get p).fname, none, 0, 0), s)) with
        | (none, s) => (false, s, R) | (some m, s) => ready_ W p R m s := by
    unfold parserInit1_ ready_
    simp only [scan_eq]
    by_cases h : [] ∈ (R.get p).keywords.dropWhile (· = [])
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      cases (R.get p).format with
      | none => rfl
      | some f =>
        simp only [posOf]
        rcases parseFormat_ f (R.get p).keywords.length ((R.get p).keywords.takeWhile (· = [])).length s with ⟨_ | ⟨fname, custom, min, max⟩, s'⟩ <;> rfl
  rw [m1]
  simp only [hp]
  refine branch (y = ·) _ _ Iff.rfl (fun _ => Iff.rfl) (fun _ => ?_)
  rw [show @fast.parseFormat = @parseFormat_ from rfl]
  refine (opt_iff _ _ _).trans ?_
  rcases (R.get p).format with _ | f
  · exact ready_iff ..
  · simp only []
    rcases parseFormat_ f (R.get p).keywords.length (posOf (R.get p).keywords) s with ⟨_ | m, s'⟩
    · exact Iff.rfl
    · exact ready_iff ..
theorem get_put (R : Reg O) (p q : Nat) (x : Parser O) : (R.put p x).get q = if q = p then x else R.get q := by
  by_cases h : q = p
  · subst h; simp [Reg.get, Reg.put]
  · have : ¬p = q := fun c => h c.symm
    simp [Reg.get, Reg.put, h, this]
theorem clear_get (p q : Nat) (R : Reg O) : (parserClear_ p R).get q = if q = p then cleared (R.get p) else R.get q := by
  unfold parserClear_; simp only [get_put]
  by_cases h : q = p <;> simp only [h, if_true, if_false]
  unfold cleared; cases (R.get p).format <;> rfl
theorem clear_mem (p : Nat) (x : Parser O) (R : Reg O) : ∀ q ∈ R.mem.map (·.1), q ∈ (parserClear_ p (R.put p x)).mem.map (·.1) := fun q h => by
  simp only [parserClear_, Reg.put, List.map_cons]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
theorem linked_congr (R R' : Reg O) (hm : ∀ q ∈ R.mem.map (·.1), q ∈ R'.mem.map (·.1)) : ∀ (l : List Nat) (h : Option Nat), (∀ q ∈ l, (R'.get q).next = (R.get q).next) → Linked R h l → Linked R' h l := by
  intro l
  induction l with
  | nil => exact fun h _ q => q
  | cons p l ih => exact fun h a q => ⟨q.1, q.2.1, hm _ q.2.2.1, by rw [a p (List.mem_cons_self ..)]; exact ih _ (fun x hx => a x (List.mem_cons_of_mem _ hx)) q.2.2.2⟩
theorem loop_fini : ∀ (l : List Nat) (n : Nat) (h : Option Nat) (R : Reg O), l.length ≤ n → Linked R h l →
    (finiLoop_ n h R).head = none ∧ ∀ q, (finiLoop_ n h R).get q = if q ∈ l then { cleared (R.get q) with next := none } else R.get q := by
  intro l
  induction l with
  | nil => intro n h R _ q; cases q; cases n <;> exact ⟨rfl, fun q => by simp [finiLoop_, Reg.get]⟩
  | cons p l ih =>
    intro n h R hn q
    obtain ⟨rfl, h1, h2, h3⟩ := q
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have g : ∀ q, (parserClear_ p (R.put p { R.get p with next := none })).get q = if q = p then { cleared (R.get p) with next := none } else R.get q := fun q => by
      rw [clear_get, get_put]; by_cases e : q = p
      · simp [e, cleared]
      · simp [e, get_put]
    have IH := ih n (R.get p).next (parserClear_ p (R.put p { R.get p with next := none })) (by simp at hn; omega)
      (linked_congr R _ (clear_mem p _ R) l _ (fun q hq => by rw [g, if_neg (fun e : q = p => by subst e; exact h1 hq)]) h3)
    refine ⟨IH.1, fun q => ?_⟩
    show (finiLoop_ n _ _).get q = _
    rw [IH.2, g]
    by_cases e : q = p
    · subst e; simp [h1]
    · simp [e]
theorem linked_nodup (R : Reg O) : ∀ (l : List Nat) (h : Option Nat), Linked R h l → l.Nodup ∧ ∀ q ∈ l, q ∈ R.mem.map (·.1) := by
  intro l
  induction l with
  | nil => exact fun _ _ => ⟨List.nodup_nil, fun q h => by cases h⟩
  | cons p l ih => intro h q; have := ih _ q.2.2.2; exact ⟨List.nodup_cons.2 ⟨q.2.1, this.1⟩, fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact q.2.2.1
      · exact this.2 x hx⟩
theorem count_le : ∀ (l m : List Nat), l.Nodup → (∀ q ∈ l, q ∈ m) → l.length ≤ m.length := by
  intro l
  induction l with
  | nil => intro m _ _; simp
  | cons p l ih =>
    intro m h1 h2
    obtain ⟨h3, h4⟩ := List.nodup_cons.1 h1
    have hp := h2 p (List.mem_cons_self ..)
    have := ih (m.erase p) h4 (fun q hq => (List.mem_erase_of_ne (fun e : q = p => by subst e; exact h3 hq)).2 (h2 q (List.mem_cons_of_mem _ hq)))
    rw [List.length_erase_of_mem hp] at this
    have : 0 < m.length := List.length_pos_of_mem hp
    simp; omega
theorem fini_law (R : Reg O) (l : List Nat) (h : Linked R R.head l) : (fini_ R).head = none ∧ ∀ q, (fini_ R).get q = if q ∈ l then { cleared (R.get q) with next := none } else R.get q := by
  have := linked_nodup R l _ h
  exact loop_fini l _ _ R (by have := count_le l _ this.1 this.2; simpa using this) h

/-! ### Keywords by objects -/

section
variable [DecidableEq O] (stack : List O) (nargs : Nat) (kwargs kwnames : Option O)
theorem find_law (kwnames : O) (kwstack : List O) (key : O) (s : St O S) : (key ∈ W.items kwnames s → First W (fun k => decide (k = key)) (W.items kwnames s) kwstack (find_ W kwnames kwstack key s)) ∧
    (key ∉ W.items kwnames s → First W (fun k => W.eqStr k key s) (W.items kwnames s) kwstack (find_ W kwnames kwstack key s)) := by
  have h1 : ∀ names kwstack, First W (fun k => decide (k = key)) names kwstack (findIs_ W key names kwstack) := first_law W _ _ (fun _ => rfl) (fun n _ _ => by by_cases h : n = key <;> simp [findIs_, h])
  have h2 : ∀ names kwstack, First W (fun k => W.eqStr k key s) names kwstack (findEq_ W key s names kwstack) := first_law W _ _ (fun _ => rfl) (fun _ _ _ => rfl)
  have some_ : ∀ names kwstack, key ∈ names → ∃ o, findIs_ W key names kwstack = some o := by
    intro names
    induction names with
    | nil => intro k h; cases h
    | cons n names ih => intro k h; by_cases e : n = key
                         · exact ⟨_, by simp [findIs_, e]; rfl⟩
                         · obtain ⟨o, ho⟩ := ih k.tail ((List.mem_cons.1 h).resolve_left (fun q => e q.symm)); exact ⟨o, by simp [findIs_, e, ho]⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨o, ho⟩ := some_ _ kwstack h
    have := h1 (W.items kwnames s) kwstack
    rw [ho] at this
    simpa [find_, ho] using this
  · have := (h1 (W.items kwnames s) kwstack).2 (fun k hk => decide_eq_false (fun e => h (e ▸ hk)))
    simpa [find_, this] using h2 (W.items kwnames s) kwstack
theorem namedK_iff (key : O) (E : St O S → Prop) (K : Option O → St O S → Prop) (s : St O S) : NamedK W stack nargs kwargs kwnames key E K s ↔
    (match byKey_ W kwargs kwnames (stack.drop nargs) key s with | (.error e, s) => E { s with cur := some e } | (.ok o, s) => K o s) := by
  unfold NamedK byKey_
  cases kwargs with
  | some d => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, call_iff]; rcases W.getItem d key s with ⟨e | o, s'⟩ <;> rfl
  | none => cases kwnames with
    | none => simp
    | some n => simp [fast]
theorem twiceK_iff (fname : Option T) (E K : St O S → Prop) : ∀ (keys : List O) (i : Nat) (s : St O S), TwiceK W stack nargs kwargs kwnames fname E K i keys s ↔
    (match bothKeys_ W kwargs kwnames (stack.drop nargs) fname i keys s with | .error s => E s | .ok s => K s) := by
  intro keys
  induction keys with
  | nil => intro i s; exact Iff.rfl
  | cons key keys ih =>
    intro i s
    simp only [TwiceK, bothKeys_, namedK_iff, ih]
    rcases byKey_ W kwargs kwnames (stack.drop nargs) key s with ⟨e | o, s'⟩
    · exact Iff.rfl
    · cases o <;> simp [twice_eq]
theorem given_eq (s : St O S) : given W kwargs kwnames s = countKw W kwargs kwnames s := by cases kwargs <;> cases kwnames <;> rfl
theorem unmarked_eq (k : Cur O) : (⟨unmarked k.f, k.va, k.fr⟩ : Cur O) = (let k := if k.f.headD '\x00' = '|' then { k with f := k.f.tail } else k; if k.f.headD '\x00' = '$' then { k with f := k.f.tail } else k) := by
  unfold unmarked
  simp only [head_iff _ '|' (show '|' ≠ '\x00' by decide), head_iff _ '$' (show '$' ≠ '\x00' by decide)]
  by_cases a : k.f.headD '\x00' = '|'
  · simp only [a, if_true]; split <;> rfl
  · simp only [a, if_false]; split <;> rfl
/-- vgetargskeywordsfast_impl() behind the loop -/
def tail_ (x : Parser O) (t : O) (keys : List O) : (Bool × St O S) ⊕ (Cur O × Nat × St O S) → Bool × St O S
  | .inl y => y
  | .inr (k, nkw, s) =>
    if 0 < nkw then match bothKeys_ W kwargs kwnames (stack.drop nargs) x.fname x.pos (keys.take (nargs - x.pos)) s with
      | .error s => (false, (cleanreturn_ W.toWorld false k.fr s).2)
      | .ok s => (false, (cleanreturn_ W.toWorld false k.fr (errorUnexpected_ W kwargs kwnames t x.fname s)).2)
    else (true, s)
theorem fast_iff (x : Parser O) (t : O) (keys : List O) (y : Bool × St O S) : ∀ (n i : Nat) (k : Cur O) (nkw : Nat) (s : St O S), FastParams W stack nargs kwargs kwnames x t keys y n i k nkw s ↔
    y = tail_ W stack nargs kwargs kwnames x t keys (fastLoop_ W kwargs kwnames (stack.drop nargs) x keys nargs stack n i k nkw s) := by
  intro n
  induction n with
  | zero =>
    intro i k nkw s
    unfold FastParams fastLoop_ tail_
    rw [twiceK_iff]
    simp only []
    by_cases h : nkw = 0
    · simp [h]
    · rw [if_pos (by omega)]
      refine Iff.trans ⟨fun q => q.2 h, fun q => ⟨fun c => absurd c h, fun _ => q⟩⟩ ?_
      rcases bothKeys_ W kwargs kwnames (stack.drop nargs) x.fname x.pos (keys.take (nargs - x.pos)) s with s' | s' <;> exact Iff.rfl
  | succ n ih =>
    intro i k0 nkw s
    unfold FastParams fastLoop_
    simp only [ih]
    rw [unmarked_eq]
    simp only []
    generalize hk : (if (if k0.f.headD '\x00' = '|' then { k0 with f := k0.f.tail } else k0).f.headD '\x00' = '$' then { (if k0.f.headD '\x00' = '|' then { k0 with f := k0.f.tail } else k0) with f := (if k0.f.headD '\x00' = '|' then { k0 with f := k0.f.tail } else k0).f.tail } else (if k0.f.headD '\x00' = '|' then { k0 with f := k0.f.tail } else k0)) = k
    have hf : unmarked k0.f = k.f := by rw [← (unmarked_eq k0).trans hk]
    have hv : k0.va = k.va := by rw [← (unmarked_eq k0).trans hk]
    have hr : k0.fr = k.fr := by rw [← (unmarked_eq k0).trans hk]
    simp only [hf, hv, hr]
    let P := fun r => y = tail_ W stack nargs kwargs kwnames x t keys r
    have give : ∀ (a : O) (nkw : Nat) (s : St O S), ((∀ m fr s', Gta.fns.item W.toWorld 512 k.f.length a k s = (.bad m fr, s') → Bad W fr y (Gta.fns.seterror (i + 1) m.text m.levels x.fname x.custom s')) ∧
        ∀ k' s', Gta.fns.item W.toWorld 512 k.f.length a k s = (.ok k', s') → P (fastLoop_ W kwargs kwnames (stack.drop nargs) x keys nargs stack n (i + 1) k' nkw s')) ↔
        P (match item_ W.toWorld 512 k.f.length a k s with
          | (.bad m fr, s) => .inl (cleanreturn_ W.toWorld false fr (seterror_ (i + 1) m.text m.levels x.fname x.custom s))
          | (.ok k, s) => fastLoop_ W kwargs kwnames (stack.drop nargs) x keys nargs stack n (i + 1) k nkw s) := fun a nkw s => by
      rw [show Gta.fns.item W.toWorld 512 k.f.length a k s = item_ W.toWorld 512 k.f.length a k s from rfl]
      rcases item_ W.toWorld 512 k.f.length a k s with ⟨k | ⟨m, fr⟩, s'⟩
      · exact ⟨fun h => h.2 _ _ rfl, fun h => ⟨fun m fr s' q => (by cases q), fun k s' q => (by cases q; exact h)⟩⟩
      · exact ⟨fun h => h.1 _ _ _ rfl, fun h => ⟨fun m fr s' q => (by cases q; exact h), fun k s' q => (by cases q)⟩⟩
    have without : ∀ (nkw : Nat) (s : St O S), ((i < x.min → (i < x.pos → Bad W k.fr y (s.format "TypeError" (positionalText x.fname (if min x.pos x.min < x.max then "at least" else "exactly") (min x.pos x.min) nargs))) ∧
          (x.pos ≤ i → Bad W k.fr y (s.format "TypeError" (missingText x.fname (W.text (keys.getD (i - x.pos) W.none) s) (i + 1))))) ∧
        (x.min ≤ i → (nkw = 0 → y = (true, s)) ∧ (nkw ≠ 0 →
          (∀ m, fns.skip k.f k.va = .error m → P (fastLoop_ W kwargs kwnames (stack.drop nargs) x keys nargs stack n (i + 1) k nkw s)) ∧
          ∀ g va, fns.skip k.f k.va = .ok (g, va) → P (fastLoop_ W kwargs kwnames (stack.drop nargs) x keys nargs stack n (i + 1) ⟨g, va, k.fr⟩ nkw s)))) ↔
        P (if i < x.min then
            if i < x.pos then .inl (cleanreturn_ W.toWorld false k.fr (positional_ x.fname (if Nat.min x.pos x.min < x.max then "at least" else "exactly") (Nat.min x.pos x.min) nargs s))
            else .inl (cleanreturn_ W.toWorld false k.fr (missing_ x.fname (W.text (keys.getD (i - x.pos) W.none) s) (i + 1) s))
          else if nkw = 0 then .inl (cleanreturn_ W.toWorld true k.fr s)
          else match skip_ k.f k.va with
            | .error _ => fastLoop_ W kwargs kwnames (stack.drop nargs) x keys nargs stack n (i + 1) k nkw s
            | .ok (f, va) => fastLoop_ W kwargs kwnames (stack.drop nargs) x keys nargs stack n (i + 1) { k with f := f, va := va } nkw s) := fun nkw s => by
      refine branch P _ _ Nat.not_lt.symm (fun _ => ?_) (fun _ => ?_)
      · refine branch P _ _ Nat.not_lt.symm (fun _ => ?_) (fun _ => ?_)
        · rw [positional_eq]; exact Iff.rfl
        · rw [missing_eq]; exact Iff.rfl
      · refine branch P _ _ Iff.rfl (fun _ => Iff.rfl) (fun _ => ?_)
        rw [show fns.skip k.f k.va = skip_ k.f k.va from rfl]
        rcases skip_ k.f k.va with m | ⟨g, va⟩
        · exact ⟨fun h => h.1 _ rfl, fun h => ⟨fun m' q => h, fun g va q => (by cases q)⟩⟩
        · exact ⟨fun h => h.2 _ _ rfl, fun h => ⟨fun m' q => (by cases q), fun g va q => (by cases q; exact h)⟩⟩
    refine branch P _ _ Nat.not_lt.symm (fun _ => give _ _ _) (fun _ => ?_)
    refine branch P _ _ (by omega) (fun _ => ?_) (fun _ => without _ _)
    rw [namedK_iff]
    rcases byKey_ W kwargs kwnames (stack.drop nargs) (keys.getD (i - x.pos) W.none) s with ⟨e | _ | a, s'⟩
    · exact Iff.rfl
    · exact ⟨fun h => (without nkw s').1 (h.2 rfl), fun h => ⟨fun a q => (by cases q), fun _ => (without nkw s').2 h⟩⟩
    · exact ⟨fun h => (give a (nkw - 1) s').1 (h.1 _ rfl), fun h => ⟨fun a' q => (by cases q; exact (give a (nkw - 1) s').2 h), fun q => (by cases q)⟩⟩
theorem init_iff (p : Nat) (s : St O S) (R : Reg O) (E : St O S → Reg O → Prop) (K : St O S → Reg O → Prop) :
    (∀ ok s' R', fast.init W p s R = (ok, s', R') → (ok = false → E s' R') ∧ (ok = true → K s' R')) ↔ (match parserInit_ W p s R with | (false, s, R) => E s R | (true, s, R) => K s R) := by
  rw [show fast.init W p s R = parserInit_ W p s R from rfl]
  rcases parserInit_ W p s R with ⟨_ | _, s', R'⟩
  · exact ⟨fun h => (h _ _ _ rfl).1 rfl, fun h ok s2 R2 q => (by cases q; exact ⟨fun _ => h, fun c => (by cases c)⟩)⟩
  · exact ⟨fun h => (h _ _ _ rfl).2 rfl, fun h ok s2 R2 q => (by cases q; exact ⟨fun c => (by cases c), fun _ => h⟩)⟩
theorem tuple_iff (s : St O S) : (∃ n, kwnames = some n ∧ W.isTuple n s = false) ↔ kwnames.any (fun n => !W.isTuple n s) = true := by cases kwnames <;> simp
theorem tuple_iff2 (s : St O S) : (∀ n, kwnames = some n → W.isTuple n s = true) ↔ ¬kwnames.any (fun n => !W.isTuple n s) = true := by cases kwnames <;> simp
theorem badcall_eq (line : String) (n : Nat) (h : ':' :: nat n = cs line) (s : St O S) : s.format "SystemError" (W.file ++ cs line ++ cs ": bad argument to internal function") = badCall W.toWorld n s := by rw [← h]; simp [badCall]
theorem text_split (a : String) (b : String) (h : cs b = cs a ++ cs ": bad argument to internal function") (s : St O S) : s.format "SystemError" (W.file ++ cs b) = s.format "SystemError" (W.file ++ cs a ++ cs ": bad argument to internal function") := by rw [h]; simp
theorem bad2307 (s : St O S) : s.format "SystemError" (W.file ++ cs ":2307: bad argument to internal function") = badCall W.toWorld 2307 s := (text_split W ":2307" _ (by decide +kernel) s).trans (badcall_eq W _ 2307 (by decide +kernel) s)
theorem bad2312 (s : St O S) : s.format "SystemError" (W.file ++ cs ":2312: bad argument to internal function") = badCall W.toWorld 2312 s := (text_split W ":2312" _ (by decide +kernel) s).trans (badcall_eq W _ 2312 (by decide +kernel) s)
theorem bad2505 (s : St O S) : s.format "SystemError" (W.file ++ cs ":2505: bad argument to internal function") = badCall W.toWorld 2505 s := (text_split W ":2505" _ (by decide +kernel) s).trans (badcall_eq W _ 2505 (by decide +kernel) s)
theorem bad2536 (s : St O S) : s.format "SystemError" (W.file ++ cs ":2536: bad argument to internal function") = badCall W.toWorld 2536 s := (text_split W ":2536" _ (by decide +kernel) s).trans (badcall_eq W _ 2536 (by decide +kernel) s)
theorem bad2541 (s : St O S) : s.format "SystemError" (W.file ++ cs ":2541: bad argument to internal function") = badCall W.toWorld 2541 s := (text_split W ":2541" _ (by decide +kernel) s).trans (badcall_eq W _ 2541 (by decide +kernel) s)
/-- vgetargskeywordsfast_impl() behind parser_init(), with R beside it -/
def fits_ (x : Parser O) (va : List (VA O)) (s : St O S) : Bool × St O S :=
  let t := x.kwtuple.getD W.none
  let keys := W.items t s
  let len := x.pos + keys.length
  let nkw := countKw W kwargs kwnames s
  if 8 < len ∧ W.alloc (len * 16) s = false then (false, s.format "MemoryError" [])
  else if len < nargs + nkw then (false, atMost_ x.fname len nargs nkw s)
  else if x.max < nargs then (false, tooMany_ x.fname (if x.min < x.max then "at most" else "exactly") x.max nargs s)
  else tail_ W stack nargs kwargs kwnames x t keys (fastLoop_ W kwargs kwnames (stack.drop nargs) x keys nargs stack len 0 ⟨x.format.getD [], va, []⟩ nkw s)
theorem fastImpl_eq (p : Nat) (va : List (VA O)) (s : St O S) (R : Reg O) : fastImpl_ W stack nargs kwargs kwnames (some p) va s R =
    if kwnames.any (fun n => !W.isTuple n s) = true then (false, badCall W.toWorld 2312 s, R) else
    match parserInit_ W p s R with
    | (false, s, R) => (false, s, R)
    | (true, s, R) => ((fits_ W stack nargs kwargs kwnames (R.get p) va s).1, (fits_ W stack nargs kwargs kwnames (R.get p) va s).2, R) := by
  unfold fastImpl_ fits_
  simp only []
  split
  · rfl
  rcases parserInit_ W p s R with ⟨_ | _, s', R'⟩
  · rfl
  simp only []
  split
  · rfl
  split
  · rfl
  split
  · rfl
  unfold tail_
  rcases fastLoop_ W kwargs kwnames (stack.drop nargs) (R'.get p) (W.items ((R'.get p).kwtuple.getD W.none) s') nargs stack ((R'.get p).pos + (W.items ((R'.get p).kwtuple.getD W.none) s').length) 0 ⟨(R'.get p).format.getD [], va, []⟩ (countKw W kwargs kwnames s') s' with ⟨b, s2⟩ | ⟨k, nkw, s2⟩
  · rfl
  simp only []
  split
  · rcases bothKeys_ W kwargs kwnames (stack.drop nargs) (R'.get p).fname (R'.get p).pos ((W.items ((R'.get p).kwtuple.getD W.none) s').take (nargs - (R'.get p).pos)) s2 with s3 | s3 <;> rfl
  · rfl
theorem alloc_iff (len : Nat) (a : Bool) : (len ≤ 8 ∨ a = true) ↔ ¬(8 < len ∧ a = false) := by cases a <;> simp
theorem fits_iff (x : Parser O) (va : List (VA O)) (s' : St O S) (y : Bool × St O S) :
    (let t := x.kwtuple.getD W.none
      let keys := W.items t s'
      let len := x.pos + keys.length
      let nkw := given W kwargs kwnames s'
      (8 < len ∧ W.alloc (len * 16) s' = false → y = (false, s'.format "MemoryError" [])) ∧ (len ≤ 8 ∨ W.alloc (len * 16) s' = true →
        (len < nargs + nkw → y = (false, s'.format "TypeError" (atMostText x.fname len nargs (nargs + nkw)))) ∧ (nargs + nkw ≤ len →
          (x.max < nargs → y = (false, s'.format "TypeError" (tooManyText x.fname (if x.min < x.max then "at most" else "exactly") x.max nargs))) ∧ (nargs ≤ x.max →
            FastParams W stack nargs kwargs kwnames x t keys y len 0 ⟨x.format.getD [], va, []⟩ nkw s')))) ↔ y = fits_ W stack nargs kwargs kwnames x va s' := by
  unfold fits_
  simp only [given_eq, fast_iff]
  refine branch (y = ·) _ _ (alloc_iff _ _) (fun _ => Iff.rfl) (fun _ => ?_)
  refine branch (y = ·) _ _ Nat.not_lt.symm (fun _ => ?_) (fun _ => ?_)
  · rw [atMost_eq]
  refine branch (y = ·) _ _ Nat.not_lt.symm (fun _ => ?_) (fun _ => Iff.rfl)
  rw [tooMany_eq]
theorem fastAt_iff (parser : Option Nat) (va : List (VA O)) (s : St O S) (R : Reg O) (y : Bool × St O S × Reg O) : FastAt W stack nargs kwargs kwnames parser va s R y ↔ y = fastImpl_ W stack nargs kwargs kwnames parser va s R := by
  unfold FastAt
  rw [bad2307, bad2312]
  rcases parser with _ | p
  · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun p q => (by cases q)⟩⟩
  refine Iff.trans ⟨fun h => h.2 p rfl, fun h => ⟨fun q => (by cases q), fun p' q => (by cases q; exact h)⟩⟩ ?_
  rw [fastImpl_eq, tuple_iff, tuple_iff2]
  refine branch (y = ·) _ _ Iff.rfl (fun _ => Iff.rfl) (fun _ => ?_)
  refine (init_iff W p s R _ _).trans ?_
  rcases parserInit_ W p s R with ⟨_ | _, s', R'⟩
  · exact Iff.rfl
  simp only []
  have := fits_iff W stack nargs kwargs kwnames (R'.get p) va s' (y.1, y.2.1)
  rw [this]
  obtain ⟨a, b, c⟩ := y
  constructor
  · rintro ⟨h1, h2⟩; simp only [Prod.ext_iff] at h2 ⊢; exact ⟨h2.1, h2.2, h1⟩
  · intro h; simp only [Prod.ext_iff] at h ⊢; exact ⟨h.2.2, h.1, h.2.1⟩
theorem fastEntry_iff (args keywords : Option O) (parser : Option Nat) (va : List (VA O)) (s : St O S) (R : Reg O) (y : Bool × St O S × Reg O) : FastEntry W args keywords parser va s R y ↔ y = fast_ W args keywords parser va s R := by
  unfold FastEntry fast_
  rw [bad2505]
  rcases args with _ | a
  · simp
  have e : ((∃ a', some a = some a' ∧ W.isTuple a' s = true) ∧ (∀ d, keywords = some d → W.isDict d s = true)) ↔ ¬(W.isTuple a s = false ∨ keywords.any (fun d => !W.isDict d s) = true) := by
    cases keywords <;> simp
  simp only [e, Classical.not_not]
  refine Iff.trans ⟨fun h => (⟨h.1, fun q => h.2 a q rfl⟩ : _ ∧ (¬(W.isTuple a s = false ∨ keywords.any (fun d => !W.isDict d s) = true) → FastAt W (W.items a s) (W.items a s).length keywords none parser va s R y)), fun h => ⟨h.1, fun a' q c => (by cases c; exact h.2 q)⟩⟩ ?_
  exact branch (y = ·) _ _ Iff.rfl (fun _ => Iff.rfl) (fun _ => fastAt_iff ..)

/-! ### _PyArg_UnpackKeywords() -/

section
variable (fname : Option T) (t : O) (keys : List O) (posonly minpos maxpos limit : Nat) (y : Arr × Bufs O × St O S)
def after_unpack (r : (Bufs O × St O S) ⊕ (Nat × Bufs O × St O S)) : Arr × Bufs O × St O S := match r with
  | .inl (b, s) => (.null, b, s)
  | .inr (nkw, b, s) =>
    if 0 < nkw then match bothKeys_ W kwargs kwnames (stack.drop nargs) fname posonly (keys.take (nargs - posonly)) s with
      | .error s => (.null, b, s)
      | .ok s => (.null, b, errorUnexpected_ W kwargs kwnames t fname s)
    else (.buf, b, s)
theorem over_iff (nkw : Nat) (b : Bufs O) (s : St O S) : ((nkw = 0 → y = (.buf, b, s)) ∧ (nkw ≠ 0 → TwiceK W stack nargs kwargs kwnames fname (fun s => y = (.null, b, s)) (fun s => y = (.null, b, fns.strange W kwargs kwnames t fname s)) posonly (keys.take (nargs - posonly)) s)) ↔
    y = after_unpack W stack nargs kwargs kwnames fname t keys posonly (.inr (nkw, b, s)) := by
  unfold after_unpack
  rw [twiceK_iff]
  simp only []
  by_cases h : nkw = 0
  · simp [h]
  · rw [if_pos (by omega)]
    refine Iff.trans ⟨fun q => q.2 h, fun q => ⟨fun c => absurd c h, fun _ => q⟩⟩ ?_
    rcases bothKeys_ W kwargs kwnames (stack.drop nargs) fname posonly (keys.take (nargs - posonly)) s with s' | s' <;> exact Iff.rfl
theorem slots_iff : ∀ (n i nkw : Nat) (b : Bufs O) (s : St O S), Slots W stack nargs kwargs kwnames fname t keys posonly minpos maxpos limit y n i nkw b s ↔
    y = after_unpack W stack nargs kwargs kwnames fname t keys posonly (unpackLoop_ W kwargs kwnames (stack.drop nargs) fname keys posonly minpos maxpos limit n i nkw b s) := by
  intro n
  induction n with
  | zero => intro i nkw b s; unfold Slots unpackLoop_; exact over_iff ..
  | succ n ih =>
    intro i nkw b s
    unfold Slots unpackLoop_
    simp only [ih, over_iff]
    let P := fun r => y = after_unpack W stack nargs kwargs kwnames fname t keys posonly r
    have put : ∀ (o : Option O) (s : St O S), ((∀ a, o = some a → P (unpackLoop_ W kwargs kwnames (stack.drop nargs) fname keys posonly minpos maxpos limit n (i + 1) (nkw - 1) ((i, some a) :: b) s)) ∧ (o = none →
        (i < minpos ∨ (maxpos ≤ i ∧ i < limit) → y = (.null, (i, none) :: b, s.format "TypeError" (missingText fname (W.text (keys.getD (i - posonly) W.none) s) (i + 1)))) ∧
        (¬(i < minpos ∨ (maxpos ≤ i ∧ i < limit)) → P (unpackLoop_ W kwargs kwnames (stack.drop nargs) fname keys posonly minpos maxpos limit n (i + 1) nkw ((i, none) :: b) s)))) ↔
        P (match o with
          | some _ => unpackLoop_ W kwargs kwnames (stack.drop nargs) fname keys posonly minpos maxpos limit n (i + 1) (nkw - 1) ((i, o) :: b) s
          | none =>
            if i < minpos ∨ (maxpos ≤ i ∧ i < limit) then .inl ((i, o) :: b, missing_ fname (W.text (keys.getD (i - posonly) W.none) s) (i + 1) s)
            else unpackLoop_ W kwargs kwnames (stack.drop nargs) fname keys posonly minpos maxpos limit n (i + 1) nkw ((i, o) :: b) s) := fun o s => by
      rcases o with _ | a
      · refine Iff.trans ⟨fun h => h.2 rfl, fun h => ⟨fun a c => (by cases c), fun _ => h⟩⟩ ?_
        refine branch P _ _ Iff.rfl (fun _ => ?_) (fun _ => Iff.rfl)
        rw [missing_eq]; exact Iff.rfl
      · exact ⟨fun h => h.1 _ rfl, fun h => ⟨fun a c => (by cases c; exact h), fun c => (by cases c)⟩⟩
    refine branch P (nkw ≠ 0) _ (by simp) (fun _ => ?_) (fun h0 => ?_)
    · rw [namedK_iff]
      rcases byKey_ W kwargs kwnames (stack.drop nargs) (keys.getD (i - posonly) W.none) s with ⟨e | o, s'⟩
      · exact Iff.rfl
      · exact put o s'
    · have h0 : nkw = 0 := by simpa using h0
      exact branch P _ _ Nat.not_le.symm (fun _ => by rw [h0]) (fun _ => ⟨fun q => (put none s).1 ⟨fun a c => (by cases c), fun _ => q.2 trivial⟩, fun q => ⟨fun a c => (by cases c), fun _ => ((put none s).2 q).2 rfl⟩⟩)
end
theorem copy_eq : ∀ (l : List O) (i : Nat) (b : Bufs O), copy_ i l b = ((l.mapIdx fun j a => (i + j, some a)).reverse ++ b) := by
  intro l
  induction l with
  | nil => intro i b; rfl
  | cons a l ih => intro i b; rw [copy_, ih, List.mapIdx_cons]; simp [Nat.add_assoc, Nat.add_comm 1]
/-- _PyArg_UnpackKeywords() behind parser_init(), with R beside it -/
def unpacked_ (args : Option (List O)) (minpos maxpos minkw : Nat) (varpos : Bool) (b : Bufs O) (x : Parser O) (s : St O S) : Arr × Bufs O × St O S :=
  let t := x.kwtuple.getD W.none
  let keys := W.items t s
  let least := Nat.min x.pos minpos
  let len := x.pos + keys.length
  let nkw := countKw W kwargs kwnames s
  if nkw = 0 ∧ minkw = 0 ∧ minpos ≤ nargs ∧ (varpos = true ∨ nargs ≤ maxpos) then (if args = none ∧ nargs = 0 then .buf else .args, b, s)
  else if varpos = false ∧ len < nargs + nkw then (.null, b, atMost_ x.fname len nargs nkw s)
  else if varpos = false ∧ maxpos < nargs then (.null, b, tooMany_ x.fname (if minpos < maxpos then "at most" else "exactly") maxpos nargs s)
  else if nargs < least then (.null, b, positional_ x.fname (if varpos = true ∨ least < maxpos then "at least" else "exactly") least nargs s)
  else
    let used := if varpos = true then Nat.min maxpos nargs else nargs
    after_unpack W ((args.getD []).drop (nargs - used)) used kwargs kwnames x.fname t keys x.pos (unpackLoop_ W kwargs kwnames ((args.getD []).drop nargs) x.fname keys x.pos minpos maxpos (if minkw ≠ 0 then maxpos + minkw else minpos)
      (len - Nat.max used x.pos) (Nat.max used x.pos) nkw (copy_ 0 ((args.getD []).take used) b) s)
theorem unpack_eq (args : Option (List O)) (minpos maxpos minkw : Nat) (varpos : Bool) (b : Bufs O) (p : Nat) (s : St O S) (R : Reg O) : unpackKeywords_ W args nargs kwargs kwnames (some p) minpos maxpos minkw varpos b s R =
    if kwnames.any (fun n => !W.isTuple n s) = true then (.null, b, badCall W.toWorld 2541 s, R) else
    match parserInit_ W p s R with
    | (false, s, R) => (.null, b, s, R)
    | (true, s, R) => let z := unpacked_ W nargs kwargs kwnames args minpos maxpos minkw varpos b (R.get p) s; (z.1, z.2.1, z.2.2, R) := by
  unfold unpackKeywords_ unpacked_
  simp only []
  split
  · rfl
  rcases parserInit_ W p s R with ⟨_ | _, s', R'⟩
  · rfl
  simp only []
  split
  · cases args <;> simp
  split
  · rfl
  split
  · rfl
  split
  · rfl
  generalize hu : (if varpos = true then Nat.min maxpos nargs else nargs) = used
  have hd : ((args.getD []).drop (nargs - used)).drop used = (args.getD []).drop nargs := by
    rw [List.drop_drop]; congr 1
    have : used ≤ nargs := by rw [← hu]; cases varpos <;> simp [Nat.min_le_right]
    omega
  unfold after_unpack
  rw [hd]
  rcases unpackLoop_ W kwargs kwnames ((args.getD []).drop nargs) (R'.get p).fname (W.items ((R'.get p).kwtuple.getD W.none) s') (R'.get p).pos minpos maxpos (if minkw ≠ 0 then maxpos + minkw else minpos)
    ((R'.get p).pos + (W.items ((R'.get p).kwtuple.getD W.none) s').length - Nat.max used (R'.get p).pos) (Nat.max used (R'.get p).pos) (countKw W kwargs kwnames s') (copy_ 0 ((args.getD []).take used) b) s' with ⟨b2, s2⟩ | ⟨nkw, b2, s2⟩
  · rfl
  simp only []
  split
  · rcases bothKeys_ W kwargs kwnames ((args.getD []).drop nargs) (R'.get p).fname (R'.get p).pos ((W.items ((R'.get p).kwtuple.getD W.none) s').take (used - (R'.get p).pos)) s2 with s3 | s3 <;> rfl
  · rfl
theorem unpackAt_iff (args : Option (List O)) (parser : Option Nat) (minpos maxpos minkw : Nat) (varpos : Bool) (b : Bufs O) (s : St O S) (R : Reg O) (y : Arr × Bufs O × St O S × Reg O) :
    UnpackAt W nargs kwargs kwnames args parser minpos maxpos minkw varpos b s R y ↔ y = unpackKeywords_ W args nargs kwargs kwnames parser minpos maxpos minkw varpos b s R := by
  unfold UnpackAt
  rw [bad2536, bad2541]
  rcases parser with _ | p
  · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun p q => (by cases q)⟩⟩
  refine Iff.trans ⟨fun h => h.2 p rfl, fun h => ⟨fun q => (by cases q), fun p' q => (by cases q; exact h)⟩⟩ ?_
  rw [unpack_eq, tuple_iff, tuple_iff2]
  refine branch (y = ·) _ _ Iff.rfl (fun _ => Iff.rfl) (fun _ => ?_)
  refine (init_iff W p s R _ _).trans ?_
  rcases parserInit_ W p s R with ⟨_ | _, s', R'⟩
  · exact Iff.rfl
  simp only []
  obtain ⟨y1, y2, y3, y4⟩ := y
  have key : ∀ A : Prop, (A ↔ (y1, y2, y3) = unpacked_ W nargs kwargs kwnames args minpos maxpos minkw varpos b (R'.get p) s') → ((y4 = R' ∧ A) ↔ (y1, y2, y3, y4) = ((unpacked_ W nargs kwargs kwnames args minpos maxpos minkw varpos b (R'.get p) s').1,
      (unpacked_ W nargs kwargs kwnames args minpos maxpos minkw varpos b (R'.get p) s').2.1, (unpacked_ W nargs kwargs kwnames args minpos maxpos minkw varpos b (R'.get p) s').2.2, R')) := fun A h => by
    rw [h]; simp only [Prod.ext_iff]
    exact ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2, h.1⟩, fun h => ⟨h.2.2.2, h.1, h.2.1, h.2.2.1⟩⟩
  apply key
  unfold unpacked_
  simp only [given_eq, slots_iff]
  refine branch ((y1, y2, y3) = ·) _ _ Iff.rfl (fun _ => Iff.rfl) (fun _ => ?_)
  refine branch ((y1, y2, y3) = ·) _ _ Iff.rfl (fun _ => ?_) (fun _ => ?_)
  · rw [atMost_eq]
  refine branch ((y1, y2, y3) = ·) _ _ Iff.rfl (fun _ => ?_) (fun _ => ?_)
  · rw [tooMany_eq]
  refine branch ((y1, y2, y3) = ·) _ _ Nat.not_lt.symm (fun _ => ?_) (fun _ => ?_)
  · rw [positional_eq]
  have hl : (if minkw = 0 then minpos else maxpos + minkw) = (if minkw ≠ 0 then maxpos + minkw else minpos) := by by_cases h : minkw = 0 <;> simp [h]
  have hd : ((args.getD []).drop (nargs - (if varpos = true then min maxpos nargs else nargs))).drop (if varpos = true then min maxpos nargs else nargs) = (args.getD []).drop nargs := by
    rw [List.drop_drop]; congr 1; split <;> omega
  rw [hd, copy_eq, hl]
  simp only [Nat.zero_add]
end
end
theorem fastLaw : FastLaw fast where
  parseFormat format total npos s _ := (format_iff ..).2 (parseFormat_eq ..)
  init1 W p s R := (init1_iff ..).2 rfl
  init W p s R := by
    refine ⟨fun h => ?_, fun h => (init1_iff ..).2 ?_⟩
    · simp [fast, parserInit_, h]
    · simp [fast, parserInit_, h]
  clear p R := ⟨rfl, by simp [fast, clear_get], fun q h => by simp [fast, clear_get, h]⟩
  fini R l h := fini_law R l h
  find W kwnames kwstack key s := find_law W kwnames kwstack key s
  impl W stack nargs kwargs kwnames parser va s R := (fastAt_iff ..).2 rfl
  fast W args keywords parser va s R := (fastEntry_iff ..).2 rfl
  tuple W args keywords parser va s R := (fastEntry_iff ..).2 rfl
  tupleSizeT W args keywords parser va s R := (fastEntry_iff ..).2 rfl
  stack W stack nargs kwnames parser va s R := (fastAt_iff ..).2 rfl
  stackSizeT W stack nargs kwnames parser va s R := (fastAt_iff ..).2 rfl
  unpack W args nargs kwargs kwnames parser minpos maxpos minkw varpos b s R := (unpackAt_iff ..).2 rfl
end PyLean.CoreLibs.Gkw
