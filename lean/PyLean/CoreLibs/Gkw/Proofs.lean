import PyLean.CoreLibs.Gkw.Laws

/-! The laws hold for the functions as they are written, and they admit no other answer. -/

namespace PyLean.CoreLibs.Gkw

open PyLean.CoreLibs.Gta

variable {O S : Type}

/-! ### Small steps -/

theorem call_iff {α : Type} (r : Except (Exc O) α × St O S) (E : St O S → Prop) (K : α → St O S → Prop) :
    Call r E K ↔ (match r with | (.error e, s) => E { s with cur := some e } | (.ok a, s) => K a s) := by
  rcases r with ⟨e | a, s⟩ <;> simp only [Call]
  · exact ⟨fun h => h.1 _ _ rfl, fun h => ⟨fun e' s' q => by cases q; exact h, fun a s' q => by cases q⟩⟩
  · exact ⟨fun h => h.2 _ _ rfl, fun h => ⟨fun e' s' q => (by cases q), fun a s' q => by cases q; exact h⟩⟩
theorem res_iff {E α : Type} (r : Except E α × St O S) (P : E → St O S → Prop) (Q : α → St O S → Prop) :
    ((∀ e s', r = (.error e, s') → P e s') ∧ ∀ a s', r = (.ok a, s') → Q a s') ↔ (match r with | (.error e, s) => P e s | (.ok a, s) => Q a s) := by
  rcases r with ⟨e | a, s⟩
  · exact ⟨fun h => h.1 _ _ rfl, fun h => ⟨fun e' s' q => by cases q; exact h, fun a s' q => by cases q⟩⟩
  · exact ⟨fun h => h.2 _ _ rfl, fun h => ⟨fun e' s' q => (by cases q), fun a s' q => by cases q; exact h⟩⟩
theorem opt_iff {α : Type} (r : Option α × St O S) (P : St O S → Prop) (Q : α → St O S → Prop) :
    (∀ t s', r = (t, s') → (t = none → P s') ∧ ∀ t', t = some t' → Q t' s') ↔ (match r with | (none, s) => P s | (some t, s) => Q t s) := by
  rcases r with ⟨_ | t, s⟩
  · exact ⟨fun h => (h _ _ rfl).1 rfl, fun h t s' q => by cases q; exact ⟨fun _ => h, fun t q => by cases q⟩⟩
  · exact ⟨fun h => (h _ _ rfl).2 _ rfl, fun h t s' q => by cases q; exact ⟨fun q => (by cases q), fun t q => by cases q; exact h⟩⟩
theorem func_eq (n : Nat) (f : Option T) : func_ n f = funcName n f := by cases f <;> rfl
theorem this_eq (f : Option T) : this_ f = thisName f := by cases f <;> rfl
theorem nat_eq (n : Nat) : int (n : Int) = nat n := num_eq n
theorem many_nat (w : String) (n : Nat) : many w n = nat n ++ ' ' :: (cs w ++ plural n) := by
  simp only [many, nat_eq, plural, List.append_assoc, List.cons_append]
  by_cases h : n = 1 <;> simp [h]; omega
theorem atMost_eq (f : Option T) (len nargs k : Nat) (s : St O S) : atMost_ f len nargs k s = s.format "TypeError" (atMostText f len nargs (nargs + k)) := by
  have e : cs "keyword argument" = cs "keyword " ++ cs "argument" := by decide
  unfold atMost_ atMostText; rw [func_eq, many_nat]
  by_cases h : nargs = 0 <;> simp [h, e]
theorem positional_eq (f : Option T) (how : String) (n k : Nat) (s : St O S) : positional_ f how n k s = s.format "TypeError" (positionalText f how n k) := by
  have e : cs " positional argument" = ' ' :: cs "positional argument" := by decide
  unfold positional_ positionalText; rw [func_eq, many_nat]; simp [e]
theorem tooMany_eq (f : Option T) (how : String) (n k : Nat) (s : St O S) : tooMany_ f how n k s = s.format "TypeError" (tooManyText f how n k) := by
  unfold tooMany_ tooManyText; by_cases h : n = 0
  · rw [if_pos h, if_pos h, func_eq]
  · rw [if_neg h, if_neg h, positional_eq]
theorem missing_eq (f : Option T) (n : T) (k : Nat) (s : St O S) : missing_ f n k s = s.format "TypeError" (missingText f n k) := by unfold missing_ missingText; rw [func_eq]
theorem twice_eq (f : Option T) (n : T) (k : Nat) (s : St O S) : twice_ f n k s = s.format "TypeError" (twiceText f n k) := by unfold twice_ twiceText; rw [func_eq]
theorem ended_eq (f : T) : Ended f = isEnd f := by
  cases f with
  | nil => rfl
  | cons c f => by_cases h1 : c = '\x00' <;> by_cases h2 : c = ';' <;> by_cases h3 : c = ':' <;> simp [Ended, isEnd, h1, h2, h3]
theorem head_iff (f : T) (c : Char) (h : c ≠ '\x00') : f.head? = some c ↔ f.headD '\x00' = c := by
  cases f with
  | nil => simp; exact fun q => h q.symm
  | cons d f => simp

/-! ### skipitem() -/

theorem drop2 {α : Type} (l : List α) : l.drop 2 = l.tail.tail := by rcases l with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
theorem drop3 {α : Type} (l : List α) : l.drop 3 = l.tail.tail.tail := by rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl
def oneAt (f : T) (va : List (VA O)) : Except String (T × List (VA O)) := match unitOf f with | some (g, k) => .ok (g, va.drop k) | none => .error "impossible<bad format char>"
set_option maxRecDepth 8000 in
theorem one_eq (c : Char) (f : T) (va : List (VA O)) (h : c ≠ ')') : skipOne_ (c :: f) va = oneAt (c :: f) va := by
  by_cases h1 : c ∈ ones
  · simp only [ones, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [skipOne_, ones, oneAt, unitOf, units, cs, List.findSome?, List.isPrefixOf]
  by_cases he : c = 'e'
  · subst he
    rcases f with _ | ⟨d, f⟩
    · simp [skipOne_, ones, oneAt, unitOf, units, cs, List.findSome?, List.isPrefixOf, badChar]
    · by_cases d1 : d = 's' <;> by_cases d2 : d = 't' <;> (try subst d) <;> (try simp_all) <;> rcases f with _ | ⟨x, f⟩ <;> (try (by_cases x1 : x = '#')) <;> (try (have y1 := Ne.symm x1)) <;> (try (have y2 := Ne.symm d1)) <;> (try (have y3 := Ne.symm d2)) <;>
        simp_all [skipOne_, skipText_, ones, oneAt, unitOf, units, cs, List.findSome?, List.isPrefixOf, badChar, drop2, drop3]
  by_cases hs : c = 's' ∨ c = 'z' ∨ c = 'y' ∨ c = 'w' ∨ c = 'O'
  · rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases f with _ | ⟨x, f⟩ <;> (try (by_cases x1 : x = '#')) <;> (try (by_cases x2 : x = '*')) <;> (try (by_cases x3 : x = '!')) <;> (try (by_cases x4 : x = '&')) <;>
      (try (have y1 := Ne.symm x1)) <;> (try (have y2 := Ne.symm x2)) <;> (try (have y3 := Ne.symm x3)) <;> (try (have y4 := Ne.symm x4)) <;>
      simp_all [skipOne_, skipText_, ones, oneAt, unitOf, units, cs, List.findSome?, List.isPrefixOf, badChar, drop2, drop3]
  · simp only [not_or] at hs
    have h1' := h1
    simp only [ones, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    have : unitOf (c :: f) = none := by
      simp only [unitOf, units, cs, List.findSome?_eq_none_iff]
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      have ne : ∀ (d : Char) (t : List Char), d ≠ c → (d :: t).isPrefixOf (c :: f) = false := fun d t hd => by simp [List.isPrefixOf, hd]
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (refine if_neg ?_; rw [show ((_ : String).toList) = _ from rfl]; simp [List.isPrefixOf]; intro q; exfalso; have q := q.symm; simp_all)
    simp [skipOne_, oneAt, this, h1', he, hs, h, badChar]

theorem unit_shorter {f g : T} {k : Nat} (h : unitOf f = some (g, k)) : g.length < f.length := by
  obtain ⟨u, hu, h⟩ := List.exists_of_findSome?_eq_some h
  have pos : 0 < (cs u.1).length := (by decide : ∀ u ∈ units, 0 < (cs u.1).length) u hu
  split at h
  · rename_i hp
    have := (List.isPrefixOf_iff_prefix.1 hp).length_le
    cases h; rw [List.length_drop]; omega
  · cases h
/-- The fuel does not matter. -/
theorem passed_fuel : ∀ (n m : Nat) (f : T) (o : Nat) (va : List (VA O)), f.length < n → f.length < m → passed n f o va = passed m f o va := by
  intro n
  induction n with
  | zero => intro m f o va h; omega
  | succ n ih =>
    intro m f o va h1 h2
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have tl : ∀ c, f.head? = some c → f.tail.length < n ∧ f.tail.length < m := fun c q => by cases f with
      | nil => simp at q
      | cons d f => simp at h1 h2 ⊢; omega
    unfold passed
    by_cases a : f.head? = some '('
    · rw [if_pos a, if_pos a]; exact ih _ _ _ _ (tl _ a).1 (tl _ a).2
    rw [if_neg a, if_neg a]
    by_cases b : f.head? = some ')'
    · rw [if_pos b, if_pos b]; rcases o with _ | _ | o
      · rfl
      · rfl
      · exact ih _ _ _ _ (tl _ b).1 (tl _ b).2
    rw [if_neg b, if_neg b]
    cases q : unitOf f with
    | none => rfl
    | some r => have := unit_shorter q; by_cases h0 : o = 0 <;> simp only [h0, if_true, if_false]; exact ih _ _ _ _ (by omega) (by omega)
/-- What is left behind the item that closed a tuple, when o more are open -/
def outer (n o : Nat) : Except String (T × List (VA O)) → Except String (T × List (VA O))
  | .error m => .error m
  | .ok (g, va) => if o = 0 then .ok (g, va) else passed n g o va
def Short (f : T) (r : Except String (T × List (VA O))) : Prop := ∀ g va, r = .ok (g, va) → g.length < f.length
theorem not_unit {f : T} (h : isEnd f = true) : unitOf f = none := by
  cases f with
  | nil => rfl
  | cons c f =>
    have : c = '\x00' ∨ c = ';' ∨ c = ':' := by simpa [isEnd] using h
    rcases this with rfl | rfl | rfl <;> simp [unitOf, units, cs, List.findSome?, List.isPrefixOf]
theorem skip_all : ∀ (L : Nat) (f : T), f.length ≤ L → ∀ (n m : Nat) (va : List (VA O)), f.length < n → f.length < m →
    (skipN_ n f va = passed m f 0 va ∧ Short f (skipN_ n f va)) ∧
    ∀ k o, f.length < k → passed m f (o + 1) va = outer m o (skipIn_ (skipN_ n) k f va) ∧ Short (')' :: f) (skipIn_ (skipN_ n) k f va) := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
  intro f hL n m va hn hm
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  -- one item, with o tuples open around it
  have item : f.headD '\x00' ≠ ')' → Short f (skipN_ (n + 1) f va) ∧ (skipN_ (n + 1) f va = passed (m + 1) f 0 va) ∧
      ∀ o, isEnd f = false → passed (m + 1) f (o + 1) va = (match skipN_ (n + 1) f va with | .error e => .error e | .ok (g, va) => passed m g (o + 1) va) := by
    intro h1
    cases f with
    | nil => refine ⟨fun g va h => ?_, rfl, fun o h => ?_⟩
             · simp [skipN_, skipOne_, ones] at h
             · simp [isEnd] at h
    | cons c t =>
      have h1 : c ≠ ')' := h1
      by_cases h2 : c = '('
      · subst h2
        have IH := ih t.length (by simp at hL; omega) t (Nat.le_refl _) n m va (by simpa using hn) (by simpa using hm)
        have e : skipN_ (n + 1) ('(' :: t) va = skipIn_ (skipN_ n) (n + 1) t va := rfl
        rw [e]
        have sh := (IH.2 (n + 1) 0 (by simp at hn ⊢; omega)).2
        have p : ∀ o, passed (m + 1) ('(' :: t) o va = passed m t (o + 1) va := fun o => rfl
        refine ⟨fun g va' h => ?_, ?_, fun o _ => ?_⟩
        · have := sh g va' h; simpa using this
        · rw [p, (IH.2 (n + 1) 0 (by simp at hn ⊢; omega)).1]
          unfold outer; cases skipIn_ (skipN_ n) (n + 1) t va with
          | error e => rfl
          | ok r => rfl
        · rw [p, (IH.2 (n + 1) (o + 1) (by simp at hn ⊢; omega)).1]
          unfold outer; cases skipIn_ (skipN_ n) (n + 1) t va with
          | error e => rfl
          | ok r => rfl
      · have e : skipN_ (n + 1) (c :: t) va = oneAt (c :: t) va := by
          rw [← one_eq c t va h1]; exact if_neg h2
        rw [e]
        have p : ∀ o, passed (m + 1) (c :: t) o va = (match unitOf (c :: t) with
            | some (g, k) => if o = 0 then .ok (g, va.drop k) else passed m g o (va.drop k)
            | none => .error (if o ≠ 0 ∧ Ended (c :: t) = true then "Unmatched left paren in format string" else "impossible<bad format char>")) := fun o => by
          conv => lhs; unfold passed
          rw [if_neg (by simpa using h2), if_neg (by simpa using h1)]
          cases unitOf (c :: t) <;> rfl
        refine ⟨fun g va' h => ?_, ?_, fun o he => ?_⟩
        · unfold oneAt at h; cases q : unitOf (c :: t) with
          | none => simp [q] at h
          | some r => simp only [q] at h; cases h; exact unit_shorter q
        · rw [p]; unfold oneAt; cases unitOf (c :: t) <;> simp
        · rw [p]; unfold oneAt; cases unitOf (c :: t) with
          | none => simp [ended_eq, he]
          | some r => rfl
  refine ⟨?_, fun k o hk => ?_⟩
  · by_cases h1 : f.headD '\x00' = ')'
    · cases f with
      | nil => simp at h1
      | cons c t => have h1 : c = ')' := h1
                    subst h1
                    have e : skipN_ (n + 1) (')' :: t) va = .error "Unmatched right paren in format string" := by simp [skipN_, skipOne_, ones]
                    rw [e]; exact ⟨rfl, fun g va h => by cases h⟩
    · exact ⟨(item h1).2.1, (item h1).1⟩
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [skipIn_]
    by_cases h1 : f.headD '\x00' = ')'
    · rw [if_pos h1]
      cases f with
      | nil => simp at h1
      | cons c t =>
        have h1 : c = ')' := h1
        subst h1
        refine ⟨?_, fun g va h => by cases h; simp; omega⟩
        cases o with
        | zero => rfl
        | succ o => show passed m t (o + 1) va = passed (m + 1) t (o + 1) va; exact passed_fuel _ _ _ _ _ (by simpa using hm) (by simp at hm ⊢; omega)
    rw [if_neg h1]
    by_cases h2 : isEnd f = true
    · rw [if_pos h2]
      refine ⟨?_, fun g va h => by cases h⟩
      have a : f.head? ≠ some '(' := fun q => by cases f with
        | nil => simp at q
        | cons c t => simp at q; subst q; simp [isEnd] at h2
      have b : f.head? ≠ some ')' := fun q => h1 ((head_iff f ')' (by decide)).1 q)
      unfold passed; rw [if_neg a, if_neg b, not_unit h2, ended_eq, h2]; rfl
    · have h2 : isEnd f = false := by simpa using h2
      rw [if_neg (by simp [h2]), (item h1).2.2 o h2]
      have sh := (item h1).1
      cases q : skipN_ (n + 1) f va with
      | error e => exact ⟨rfl, fun g va h => by cases h⟩
      | ok r =>
        obtain ⟨g, va'⟩ := r
        have lt := sh g va' q
        have IH := ((ih g.length (by omega) g (Nat.le_refl _) (n + 1) m va' (by omega) (by omega)).2 k o (by omega))
        refine ⟨?_, fun g' va2 h => ?_⟩
        · show passed m g (o + 1) va' = _
          rw [IH.1]; simp only []
          unfold outer
          cases q2 : skipIn_ (skipN_ (n + 1)) k g va' with
          | error e => rfl
          | ok r => obtain ⟨g2, va2⟩ := r
                    have l2 := IH.2 g2 va2 q2
                    by_cases h0 : o = 0
                    · simp [h0]
                    · simp only [h0, if_false]; exact passed_fuel _ _ _ _ _ (by simp at l2; omega) (by simp at l2; omega)
        · have := IH.2 g' va2 h; simp at this ⊢; omega
theorem skip_law (f : T) (va : List (VA O)) (n : Nat) (h : f.length < n) : skip_ f va = passed n f 0 va := ((skip_all f.length f (Nat.le_refl _) (f.length + 1) n va (by omega) h).1).1

/-! ### The names -/

theorem empty_eq : ∀ (l : List T) (i : Nat), empty_ l i = i + (l.takeWhile (· = [])).length := by
  intro l
  induction l with
  | nil => intro i; rfl
  | cons a l ih => intro i; cases a with
    | nil => simp only [empty_, ih, List.takeWhile_cons]; simp; omega
    | cons c a => simp [empty_]
theorem count_eq : ∀ (l : List T) (i : Nat), count_ l i = if [] ∈ l then none else some (i + l.length) := by
  intro l
  induction l with
  | nil => intro i; rfl
  | cons a l ih => intro i; cases a with
    | nil => simp [count_]
    | cons c a => simp only [count_, ih]; by_cases h : [] ∈ l <;> simp [h]; omega
theorem drop_take (l : List T) : l.drop (l.takeWhile (· = [])).length = l.dropWhile (· = []) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : a = [] <;> simp [h, List.takeWhile_cons, List.dropWhile_cons]; exact ih
theorem take_drop_len (l : List T) : (l.takeWhile (· = [])).length + (l.dropWhile (· = [])).length = l.length := by
  rw [← List.length_append, List.takeWhile_append_dropWhile]
theorem scan_eq (l : List T) (s : St O S) : scanKeywords_ l s = if [] ∈ l.dropWhile (· = []) then (none, sys "Empty keyword parameter name" s) else (some (l.length, (l.takeWhile (· = [])).length), s) := by
  unfold scanKeywords_
  simp only [empty_eq, Nat.zero_add, count_eq, drop_take]
  by_cases h : [] ∈ l.dropWhile (· = []) <;> simp [h]
  exact take_drop_len l
section
variable (W : World O S)
theorem names_iff (y : Option O × St O S) : ∀ (names : List T) (l : List O) (s : St O S), Names W y names l s ↔
    y = (match newNames_ W names l s with | (.error e, s) => (none, { s with cur := some e }) | (.ok l, s) => (some (W.mkTuple l s).1, (W.mkTuple l s).2)) := by
  intro names
  induction names with
  | nil => intro l s; rfl
  | cons n names ih => intro l s; simp only [Names, call_iff, newNames_]; rcases W.newStr n s with ⟨e | o, s'⟩
                       · exact Iff.rfl
                       · exact ih _ _
theorem kwtuple_law (l : List T) (total pos : Nat) (s : St O S) : Call (W.roomTuple (total - pos) s) (fun s' => newKwtuple_ W l total pos s = (none, s')) fun _ s' => Names W (newKwtuple_ W l total pos s) ((l.drop pos).take (total - pos)) [] s' := by
  rw [call_iff]; unfold newKwtuple_
  rcases W.roomTuple (total - pos) s with ⟨e | o, s'⟩
  · rfl
  · simp only []; rw [names_iff]; rcases newNames_ W ((l.drop pos).take (total - pos)) [] s' with ⟨e | o, s2⟩ <;> rfl
theorem first_law (same : O → Bool) (g : List O → List O → Option O) (h0 : ∀ k, g [] k = none) (h1 : ∀ n names k, g (n :: names) k = if same n = true then some (k.headD W.none) else g names k.tail) :
    ∀ (names kwstack : List O), First W same names kwstack (g names kwstack) := by
  intro names
  induction names with
  | nil => intro k; exact ⟨fun i h => by simp at h, fun _ => h0 k⟩
  | cons n names ih =>
    intro k
    rw [h1]
    refine ⟨fun i hi h2 h3 => ?_, fun h => ?_⟩
    · cases i with
      | zero => rw [if_pos (by simpa using h2)]; cases k <;> rfl
      | succ i =>
        rw [if_neg (by have := h3 0 (by omega); simpa using this)]
        have := (ih k.tail).1 i (by simpa using hi) (by simpa using h2) (fun j hj => by have := h3 (j + 1) (by omega); simpa using this)
        rw [this]; cases k <;> simp
    · rw [if_neg (by simp [h n])]; exact (ih k.tail).2 fun x hx => h x (List.mem_cons_of_mem _ hx)
theorem findStr_law (key : T) (s : St O S) (names kwstack : List O) : First W (fun k => W.eqName k key s) names kwstack (findStr_ W key s names kwstack) :=
  first_law W _ (findStr_ W key s) (fun _ => rfl) (fun _ _ _ => rfl) names kwstack

/-! ### Keywords that no parameter has -/

theorem clear_cur (s : St O S) (e : Option (Exc O)) : ({ s with cur := e } : St O S).clear = s.clear := rfl
theorem told_iff (f : Option T) (key : O) (meant : Option O) (y s : St O S) : (Call (W.str key s.clear) (y = ·) fun k s =>
    (meant = none → y = s.format "TypeError" (strangeText f k)) ∧ ∀ o, meant = some o → Call (W.str o s) (y = ·) fun m s => y = s.format "TypeError" (meantText f k m)) ↔ y = told_ W f key meant s := by
  rw [call_iff]; unfold told_
  rcases W.str key s.clear with ⟨e | k, s'⟩
  · exact Iff.rfl
  · cases meant with
    | none => simp [strangeText, this_eq]
    | some o =>
      simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', call_iff]
      rcases W.str o s' with ⟨e | m, s2⟩
      · exact Iff.rfl
      · have : cs "'. Did you mean '" = '\'' :: cs ". Did you mean '" := by decide
        have e' : cs "'" = ['\''] := by decide
        simp only [meantText, strangeText, this_eq, this, e']; simp
theorem unknown_iff (f : Option T) (t key : O) (y s : St O S) : Unknown W f t key y s ↔ y = unexpected_ W f t key s := by
  unfold Unknown unexpected_; rw [call_iff]
  rcases W.toList t s with ⟨e | l, s'⟩
  · exact Iff.rfl
  · refine (res_iff (W.suggest l key s') _ _).trans ?_
    show _ ↔ y = (match W.suggest l key s' with | (.error e, s) => told_ W f key none { s with cur := some e } | (.ok o, s) => told_ W f key o s)
    rcases W.suggest l key s' with ⟨e | o, s2⟩
    · exact told_iff W f key none y s2
    · exact told_iff W f key o y s2
theorem strange_iff (f : Option T) (t : O) (y : St O S) : ∀ (ks : List O) (s : St O S), Strange W f t y ks s ↔ y = stranger_ W f t ks s := by
  intro ks
  induction ks with
  | nil => intro s; simp [Strange, stranger_, invalid_, this_eq]
  | cons k ks ih =>
    intro s
    simp only [Strange, stranger_, call_iff, ih, unknown_iff, notStr_]
    cases W.isStr k s <;> simp
    rcases W.contains t k s with ⟨e | b, s'⟩
    · exact Iff.rfl
    · cases b <;> simp
theorem strange_law (kwargs kwnames : Option O) (t : O) (f : Option T) (s : St O S) : let y := errorUnexpected_ W kwargs kwnames t f s
    (∀ d, kwargs = some d → Strange W f t y (W.keys d s) s) ∧ ∀ n, kwargs = none → kwnames = some n → Strange W f t y (W.items n s) s := by
  refine ⟨fun d h => ?_, fun n h h1 => ?_⟩ <;> rw [strange_iff] <;> simp [errorUnexpected_, keysOf, *]

/-! ### A format and a list of names -/

section
variable [DecidableEq O] (stack : List O) (nargs : Nat) (kwargs kwnames : Option O) (fname msg : Option T) (kwlist : List T)
theorem bad_iff (fr : List Clean) (y : Bool × St O S) (s : St O S) : Bad W fr y s ↔ y = cleanreturn_ W.toWorld false fr s := Iff.rfl
theorem named_iff (name : T) (E : St O S → Prop) (K : Option O → St O S → Prop) (s : St O S) : Named W stack nargs kwargs kwnames name E K s ↔
    (match byName_ W kwargs kwnames (stack.drop nargs) name s with | (.error e, s) => E { s with cur := some e } | (.ok o, s) => K o s) := by
  unfold Named byName_
  cases kwargs with
  | some d => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, call_iff]; rcases W.getName d name s with ⟨e | o, s'⟩ <;> rfl
  | none => cases kwnames with
    | none => simp
    | some n => simp [fns]
/-- What stands behind the names that have no text -/
abbrev posOf (kwlist : List T) : Nat := (kwlist.takeWhile (· = [])).length
theorem extra_iff (fr : List Clean) (y : Bool × St O S) : ∀ (ks : List O) (s : St O S), Extra W fname kwlist fr y ks s ↔ y = cleanreturn_ W.toWorld false fr (extra_ W fname (posOf kwlist) kwlist.length kwlist ks s) := by
  intro ks
  induction ks with
  | nil => intro s; simp only [Extra, extra_, bad_iff, invalid_, this_eq]
  | cons k ks ih =>
    intro s
    have hp : kwlist.length - (kwlist.dropWhile (· = [])).length = posOf kwlist := by have := take_drop_len kwlist; unfold posOf; omega
    simp only [Extra, bad_iff, ih, hp]
    rw [extra_, drop_take, notStr_]
    cases h0 : W.isStr k s with
    | false => rw [if_pos rfl]; exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun c => by cases c⟩⟩
    | true =>
      rw [if_neg (by simp)]
      by_cases h : (kwlist.dropWhile (· = [])).any (fun n => W.eqName k n s) = true
      · have h' : ∃ n ∈ kwlist.dropWhile (· = []), W.eqName k n s = true := List.any_eq_true.1 h
        have h2 : ¬∀ n ∈ kwlist.dropWhile (· = []), W.eqName k n s = false := fun q => by obtain ⟨n, a, b⟩ := h'; rw [q n a] at b; cases b
        rw [if_pos h]
        exact ⟨fun q => (q.2 rfl).1 h', fun q => ⟨fun c => (by cases c), fun _ => ⟨fun _ => q, fun c => absurd c h2⟩⟩⟩
      · have h' : ¬∃ n ∈ kwlist.dropWhile (· = []), W.eqName k n s = true := fun q => h (List.any_eq_true.2 q)
        have h2 : ∀ n ∈ kwlist.dropWhile (· = []), W.eqName k n s = false := fun n hn => by cases q : W.eqName k n s with | false => rfl | true => exact absurd ⟨n, hn, q⟩ h'
        rw [if_neg h, show fns.kwtuple W = newKwtuple_ W from rfl]
        have e := opt_iff (newKwtuple_ W kwlist kwlist.length (posOf kwlist) s) (fun s' => y = cleanreturn_ W.toWorld false fr s') (fun t' s' => ∃ z, Unknown W fname t' k z s' ∧ y = cleanreturn_ W.toWorld false fr z)
        have g : (match newKwtuple_ W kwlist kwlist.length (posOf kwlist) s with | (none, s') => y = cleanreturn_ W.toWorld false fr s' | (some t', s') => ∃ z, Unknown W fname t' k z s' ∧ y = cleanreturn_ W.toWorld false fr z) ↔
            y = cleanreturn_ W.toWorld false fr (match newKwtuple_ W kwlist kwlist.length (posOf kwlist) s with | (none, s) => s | (some t, s) => unexpected_ W fname t k s) := by
          rcases newKwtuple_ W kwlist kwlist.length (posOf kwlist) s with ⟨_ | t, s'⟩
          · exact Iff.rfl
          · exact ⟨fun ⟨z, h1, h3⟩ => by rw [h3, (unknown_iff W fname t k z s').1 h1], fun q => ⟨_, (unknown_iff W fname t k _ s').2 rfl, q⟩⟩
        refine Iff.trans ?_ (e.trans (Iff.trans ?_ g))
        rotate_left
        · rcases newKwtuple_ W kwlist kwlist.length (posOf kwlist) s with ⟨_ | t, s'⟩ <;> exact Iff.rfl
        exact ⟨fun q => (q.2 rfl).2 h2, fun q => ⟨fun c => (by cases c), fun _ => ⟨fun c => absurd c h', fun _ => q⟩⟩⟩
theorem twice_iff (fr : List Clean) (y : Bool × St O S) (K : St O S → Prop) (g : St O S → Bool × St O S) (hK : ∀ s, K s ↔ y = g s) : ∀ (names : List T) (i : Nat) (s : St O S), Twice W stack nargs kwargs kwnames fname fr y K i names s ↔
    y = (match both_ W fname kwargs kwnames (stack.drop nargs) i names s with | .error s => cleanreturn_ W.toWorld false fr s | .ok s => g s) := by
  intro names
  induction names with
  | nil => intro i s; exact hK s
  | cons name names ih =>
    intro i s
    simp only [Twice, both_, named_iff, bad_iff, ih]
    rcases byName_ W kwargs kwnames (stack.drop nargs) name s with ⟨e | o, s'⟩
    · exact Iff.rfl
    · cases o <;> simp [twice_eq]
/-- The part of vgetargskeywords_impl() behind the loop -/
def rest_ (i : Nat) (l : Loc O) (s : St O S) : Bool × St O S :=
  if l.skip = true then l.fail W (positional_ fname (if minOr (posOf kwlist) l.min < i then "at least" else "exactly") (minOr (posOf kwlist) l.min) nargs s)
  else if isEnd l.k.f = false ∧ l.k.f.headD '\x00' ≠ '|' ∧ l.k.f.headD '\x00' ≠ '$' then l.fail W (moreUnits_ l.k.f s)
  else if 0 < l.nkw then
    match both_ W fname kwargs kwnames (stack.drop nargs) (posOf kwlist) ((kwlist.take nargs).drop (posOf kwlist)) s with
    | .error s => l.fail W s
    | .ok s => l.fail W (extra_ W fname (posOf kwlist) kwlist.length kwlist (match kwargs with | some d => W.keys d s | none => (keysOf W none kwnames s).take l.nkw) s)
  else cleanreturn_ W.toWorld true l.k.fr s
theorem after_iff (y : Bool × St O S) (i : Nat) (l : Loc O) (s : St O S) : After W stack nargs kwargs kwnames fname kwlist y i l s ↔ y = rest_ W stack nargs kwargs kwnames fname kwlist i l s := by
  have hm : (l.min.map (min (posOf kwlist))).getD (posOf kwlist) = minOr (posOf kwlist) l.min := by cases l.min <;> rfl
  unfold After rest_
  simp only []
  rw [show (l.min.map (min (kwlist.takeWhile (· = [])).length)).getD (kwlist.takeWhile (· = [])).length = minOr (posOf kwlist) l.min from hm]
  cases l.skip with
  | true => simp only [if_true, true_implies, Bool.true_eq_false, reduceCtorEq, false_implies, and_true, bad_iff, positional_eq, Loc.fail]
  | false =>
    have hl : (Ended l.k.f = false ∧ l.k.f.head? ∉ [some '|', some '$']) ↔ (isEnd l.k.f = false ∧ l.k.f.headD '\x00' ≠ '|' ∧ l.k.f.headD '\x00' ≠ '$') := by
      rw [ended_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, head_iff _ _ (show '|' ≠ '\x00' by decide), head_iff _ _ (show '$' ≠ '\x00' by decide), ne_eq]
    simp only [Bool.false_eq_true, reduceCtorEq, false_implies, true_and, true_implies, if_false]
    by_cases h : isEnd l.k.f = false ∧ l.k.f.headD '\x00' ≠ '|' ∧ l.k.f.headD '\x00' ≠ '$'
    · have h' := hl.2 h
      rw [if_pos h]
      exact ⟨fun q => q.1 h', fun q => ⟨fun _ => q, fun q2 => absurd h' q2⟩⟩
    · have h' := fun q => h (hl.1 q)
      rw [if_neg h]
      by_cases h0 : l.nkw = 0
      · rw [if_neg (by omega)]
        exact ⟨fun q => (q.2 h').1 h0, fun q => ⟨fun q2 => absurd q2 h', fun _ => ⟨fun _ => q, fun q2 => absurd h0 q2⟩⟩⟩
      · rw [if_pos (by omega)]
        have key := twice_iff W stack nargs kwargs kwnames fname l.k.fr y
          (fun s => (∀ d, kwargs = some d → Extra W fname kwlist l.k.fr y (W.keys d s) s) ∧ (kwargs = none → Extra W fname kwlist l.k.fr y ((((kwnames.map fun n => W.items n s)).getD []).take l.nkw) s))
          (fun s => l.fail W (extra_ W fname (posOf kwlist) kwlist.length kwlist (match kwargs with | some d => W.keys d s | none => (keysOf W none kwnames s).take l.nkw) s))
          (fun s => by
            simp only [extra_iff, Loc.fail]
            cases kwargs with
            | some d => simp
            | none => cases kwnames <;> simp [keysOf]) ((kwlist.take nargs).drop (posOf kwlist)) (posOf kwlist) s
        exact ⟨fun q => key.1 ((q.2 h').2 h0), fun q => ⟨fun q2 => absurd q2 h', fun _ => ⟨fun q2 => absurd q2 h0, fun _ => key.2 q⟩⟩⟩
/-- What follows after a part of the loop: y is returned, or the loop is left, or it goes on. -/
def Ends (y : Bool × St O S) (i : Nat) (G : Loc O → St O S → Prop) : Next (Loc O) O S → Prop
  | .ret y' => y = y'
  | .brk l s => y = rest_ W stack nargs kwargs kwnames fname kwlist i l s
  | .go l s => G l s
theorem branch {α : Type} (P : α → Prop) (c c' : Prop) [Decidable c] (h' : c' ↔ ¬c) {A B : Prop} {a b : α} (h1 : c → (A ↔ P a)) (h2 : ¬c → (B ↔ P b)) : ((c → A) ∧ (c' → B)) ↔ P (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h, ← h1 h]; exact ⟨fun q => q.1 h, fun q => ⟨fun _ => q, fun q2 => absurd h (h'.1 q2)⟩⟩
  · rw [if_neg h, ← h2 h]; exact ⟨fun q => q.2 (h'.2 h), fun q => ⟨fun q2 => absurd q2 h, fun _ => q⟩⟩
section
variable (y : Bool × St O S) (i : Nat) (G : Loc O → St O S → Prop) (name : T)
local notation "Q" => Ends W stack nargs kwargs kwnames fname kwlist y i G
def PassP (l : Loc O) (s : St O S) : Prop := (∀ m, fns.skip l.k.f l.k.va = .error m → Bad W l.k.fr y (s.format "SystemError" (cs m ++ cs ": '" ++ l.k.f ++ cs "'"))) ∧
  ∀ g va, fns.skip l.k.f l.k.va = .ok (g, va) → G { l with k := ⟨g, va, l.k.fr⟩ } s
def GiveP (a : O) (l : Loc O) (s : St O S) : Prop :=
  (∀ m fr s', Gta.fns.item W.toWorld 512 l.k.f.length a l.k s = (.bad m fr, s') → Bad W fr y (Gta.fns.seterror (i + 1) m.text m.levels fname msg s')) ∧
  ∀ k s', Gta.fns.item W.toWorld 512 l.k.f.length a l.k s = (.ok k, s') → G { l with k := k } s'
def WithoutP (l : Loc O) (s : St O S) : Prop :=
  let needed := ∀ m, l.min = some m → i < m
  (needed → (i < posOf kwlist → PassP W y G { l with skip := true } s) ∧ (posOf kwlist ≤ i → Bad W l.k.fr y (s.format "TypeError" (missingText fname name (i + 1))))) ∧
  (¬needed → (l.nkw = 0 → y = (true, s)) ∧ (l.nkw ≠ 0 → PassP W y G l s))
def UnitP (s : St O S) (l : Loc O) : Prop :=
  (Ended l.k.f = true → Bad W l.k.fr y (s.format "SystemError" (cs "More keyword list entries (" ++ nat kwlist.length ++ cs ") than format specifiers (" ++ nat i ++ cs ")"))) ∧ (Ended l.k.f = false →
    (l.skip = true → PassP W y G l s) ∧ (l.skip = false →
      (∀ a, i < nargs → stack.getD i W.none = a → GiveP W fname msg y i G a l s) ∧ (nargs ≤ i →
        (l.nkw ≠ 0 → posOf kwlist ≤ i → Named W stack nargs kwargs kwnames name (Bad W l.k.fr y) (fun o s => (∀ a, o = some a → GiveP W fname msg y i G a { l with nkw := l.nkw - 1 } s) ∧ (o = none → WithoutP W fname kwlist y i G name l s)) s) ∧
        (l.nkw = 0 ∨ i < posOf kwlist → WithoutP W fname kwlist y i G name l s))))
def DollarP (s : St O S) (l : Loc O) : Prop :=
  (l.k.f.head? = some '$' →
    (l.max ≠ none → Sys W l.k.fr y s "Invalid format string ($ specified twice)") ∧ (l.max = none →
      let l := { l with max := some i, k := { l.k with f := l.k.f.tail } }
      (i < posOf kwlist → Sys W l.k.fr y s "Empty parameter name after $") ∧ (posOf kwlist ≤ i →
        (l.skip = true → After W stack nargs kwargs kwnames fname kwlist y i l s) ∧ (l.skip = false →
          (i < nargs → Bad W l.k.fr y (s.format "TypeError" (tooManyText fname (if l.min = none then "exactly" else "at most") i nargs))) ∧ (nargs ≤ i → UnitP W stack nargs kwargs kwnames fname msg kwlist y i G name s l))))) ∧
  (l.k.f.head? ≠ some '$' → UnitP W stack nargs kwargs kwnames fname msg kwlist y i G name s l)
theorem params_cons (names : List T) (l : Loc O) (s : St O S) : Params W stack nargs kwargs kwnames fname msg kwlist y (name :: names) i l s ↔
    let G := Params W stack nargs kwargs kwnames fname msg kwlist y names (i + 1)
    (l.k.f.head? = some '|' →
      (l.min ≠ none → Sys W l.k.fr y s "Invalid format string (| specified twice)") ∧ (l.min = none → l.max ≠ none → Sys W l.k.fr y s "Invalid format string ($ before |)") ∧
      (l.min = none → l.max = none → DollarP W stack nargs kwargs kwnames fname msg kwlist y i G name s { l with min := some i, k := { l.k with f := l.k.f.tail } })) ∧
    (l.k.f.head? ≠ some '|' → DollarP W stack nargs kwargs kwnames fname msg kwlist y i G name s l) := Iff.rfl
theorem pass_ends (l : Loc O) (s : St O S) : PassP W y G l s ↔ Q (pass_ W l s) := by
  unfold PassP pass_
  rw [show fns.skip l.k.f l.k.va = skip_ l.k.f l.k.va from rfl]
  rcases skip_ l.k.f l.k.va with m | ⟨g, va⟩
  · exact ⟨fun h => h.1 _ rfl, fun h => ⟨fun m' q => (by cases q; exact h), fun g va q => (by cases q)⟩⟩
  · exact ⟨fun h => h.2 _ _ rfl, fun h => ⟨fun m' q => (by cases q), fun g va q => (by cases q; exact h)⟩⟩
def giveN (a : O) (l : Loc O) (s : St O S) : Next (Loc O) O S := match item_ W.toWorld 512 l.k.f.length a l.k s with
  | (.bad m fr, s) => .ret (cleanreturn_ W.toWorld false fr (seterror_ (i + 1) m.text m.levels fname msg s))
  | (.ok k, s) => .go { l with k := k } s
theorem give_ends (a : O) (l : Loc O) (s : St O S) : GiveP W fname msg y i G a l s ↔ Q (giveN W fname msg i a l s) := by
  unfold GiveP giveN
  rw [show Gta.fns.item W.toWorld 512 l.k.f.length a l.k s = item_ W.toWorld 512 l.k.f.length a l.k s from rfl]
  rcases item_ W.toWorld 512 l.k.f.length a l.k s with ⟨k | ⟨m, fr⟩, s'⟩
  · exact ⟨fun h => h.2 _ _ rfl, fun h => ⟨fun m fr s' q => (by cases q), fun k s' q => (by cases q; exact h)⟩⟩
  · exact ⟨fun h => h.1 _ _ _ rfl, fun h => ⟨fun m fr s' q => (by cases q; exact h), fun k s' q => (by cases q)⟩⟩
def withoutN (l : Loc O) (s : St O S) : Next (Loc O) O S :=
  if l.min.all (i < ·) = true then
    if i < posOf kwlist then pass_ W { l with skip := true } s
    else .ret (l.fail W (missing_ fname name (i + 1) s))
  else if l.nkw = 0 then .ret (cleanreturn_ W.toWorld true l.k.fr s)
  else pass_ W l s
theorem without_ends (l : Loc O) (s : St O S) : WithoutP W fname kwlist y i G name l s ↔ Q (withoutN W fname kwlist i name l s) := by
  unfold WithoutP withoutN
  have e : (∀ m, l.min = some m → i < m) ↔ l.min.all (i < ·) = true := by cases l.min <;> simp
  simp only [e]
  refine branch _ _ _ Iff.rfl (fun _ => ?_) (fun _ => ?_)
  · refine branch _ _ _ Nat.not_lt.symm (fun _ => pass_ends ..) (fun _ => ?_)
    rw [missing_eq]; exact Iff.rfl
  · exact branch _ _ _ Iff.rfl (fun _ => Iff.rfl) (fun _ => pass_ends ..)
theorem param_ends (l : Loc O) (s : St O S) : UnitP W stack nargs kwargs kwnames fname msg kwlist y i G name s l ↔
    Q (param_ W fname msg nargs (posOf kwlist) kwlist.length kwargs kwnames stack (stack.drop nargs) i name l s) := by
  unfold UnitP
  rw [ended_eq]
  refine branch _ _ _ (by simp) (fun _ => Iff.rfl) (fun _ => ?_)
  refine branch _ _ _ (by simp) (fun _ => pass_ends ..) (fun _ => ?_)
  have e : (∀ a, i < nargs → stack.getD i W.none = a → GiveP W fname msg y i G a l s) ↔ (i < nargs → GiveP W fname msg y i G (stack.getD i W.none) l s) :=
    ⟨fun h q => h _ q rfl, fun h a q r => r ▸ h q⟩
  rw [e]
  refine branch _ _ _ Nat.not_lt.symm (fun _ => give_ends ..) (fun _ => ?_)
  have e2 : ∀ A : Prop, (l.nkw ≠ 0 → posOf kwlist ≤ i → A) ↔ (l.nkw ≠ 0 ∧ posOf kwlist ≤ i → A) := fun A => ⟨fun h q => h q.1 q.2, fun h a b => h ⟨a, b⟩⟩
  rw [e2]
  refine branch _ _ _ (by omega) (fun _ => ?_) (fun _ => without_ends ..)
  rw [named_iff]
  rcases byName_ W kwargs kwnames (stack.drop nargs) name s with ⟨e | _ | a, s'⟩
  · exact Iff.rfl
  · exact ⟨fun h => (without_ends W stack nargs kwargs kwnames fname kwlist y i G name l s').1 (h.2 rfl), fun h => ⟨fun a q => (by cases q), fun _ => (without_ends W stack nargs kwargs kwnames fname kwlist y i G name l s').2 h⟩⟩
  · exact ⟨fun h => (give_ends W stack nargs kwargs kwnames fname msg kwlist y i G a { l with nkw := l.nkw - 1 } s').1 (h.1 _ rfl),
      fun h => ⟨fun a' q => (by cases q; exact (give_ends W stack nargs kwargs kwnames fname msg kwlist y i G a { l with nkw := l.nkw - 1 } s').2 h), fun q => (by cases q)⟩⟩
/-- The parameter, when the loop was not left before it -/
def onto (g : Loc O → St O S → Next (Loc O) O S) : Next (Loc O) O S → Next (Loc O) O S
  | .ret y => .ret y
  | .brk l s => .brk l s
  | .go l s => g l s
theorem dollar_ends (l : Loc O) (s : St O S) : DollarP W stack nargs kwargs kwnames fname msg kwlist y i G name s l ↔
    Q (onto (param_ W fname msg nargs (posOf kwlist) kwlist.length kwargs kwnames stack (stack.drop nargs) i name) (dollar_ W fname nargs (posOf kwlist) i l s)) := by
  unfold DollarP dollar_
  simp only [ne_eq, head_iff l.k.f '$' (by decide)]
  refine branch (fun n => Q (onto _ n)) _ _ Iff.rfl (fun _ => ?_) (fun _ => param_ends ..)
  have e : (¬l.max = none ↔ l.max.isSome = true) ∧ (l.max = none ↔ ¬l.max.isSome = true) := by cases l.max <;> simp
  rw [e.1, e.2]
  refine branch (fun n => Q (onto _ n)) _ _ Iff.rfl (fun _ => Iff.rfl) (fun _ => ?_)
  refine branch (fun n => Q (onto _ n)) _ _ Nat.not_lt.symm (fun _ => Iff.rfl) (fun _ => ?_)
  refine branch (fun n => Q (onto _ n)) _ _ (by simp) (fun _ => after_iff ..) (fun _ => ?_)
  refine branch (fun n => Q (onto _ n)) _ _ Nat.not_lt.symm (fun _ => ?_) (fun _ => param_ends ..)
  rw [tooMany_eq]
  cases l.min <;> exact Iff.rfl
theorem bar_ends (l : Loc O) (s : St O S) : ((l.k.f.head? = some '|' →
      (l.min ≠ none → Sys W l.k.fr y s "Invalid format string (| specified twice)") ∧ (l.min = none → l.max ≠ none → Sys W l.k.fr y s "Invalid format string ($ before |)") ∧
      (l.min = none → l.max = none → DollarP W stack nargs kwargs kwnames fname msg kwlist y i G name s { l with min := some i, k := { l.k with f := l.k.f.tail } })) ∧
    (l.k.f.head? ≠ some '|' → DollarP W stack nargs kwargs kwnames fname msg kwlist y i G name s l)) ↔
    Q (onto (fun l s => onto (param_ W fname msg nargs (posOf kwlist) kwlist.length kwargs kwnames stack (stack.drop nargs) i name) (dollar_ W fname nargs (posOf kwlist) i l s)) (bar_ W i l s)) := by
  unfold bar_
  simp only [ne_eq, head_iff l.k.f '|' (by decide)]
  refine branch (fun n => Q (onto _ n)) _ _ Iff.rfl (fun _ => ?_) (fun _ => dollar_ends ..)
  have e : (¬l.min = none ↔ l.min.isSome = true) ∧ (l.min = none ↔ ¬l.min.isSome = true) := by cases l.min <;> simp
  have e2 : (¬l.max = none ↔ l.max.isSome = true) ∧ (l.max = none ↔ ¬l.max.isSome = true) := by cases l.max <;> simp
  rw [e.1, e.2, e2.1, e2.2, ← imp_and]
  refine branch (fun n => Q (onto _ n)) _ _ Iff.rfl (fun _ => Iff.rfl) (fun _ => ?_)
  exact branch (fun n => Q (onto _ n)) _ _ Iff.rfl (fun _ => Iff.rfl) (fun _ => dollar_ends ..)
end
theorem params_iff (y : Bool × St O S) : ∀ (names : List T) (i : Nat) (l : Loc O) (s : St O S), Params W stack nargs kwargs kwnames fname msg kwlist y names i l s ↔
    y = (match loop_ W fname msg nargs (posOf kwlist) kwlist.length kwargs kwnames stack (stack.drop nargs) i names l s with
      | .inl y => y | .inr (i, l, s) => rest_ W stack nargs kwargs kwnames fname kwlist i l s) := by
  intro names
  induction names with
  | nil => intro i l s; exact after_iff ..
  | cons name names ih =>
    intro i l s
    rw [params_cons]
    refine (bar_ends ..).trans ?_
    rw [loop_]
    rcases bar_ W i l s with y' | ⟨l', s'⟩ | ⟨l', s'⟩
    · exact Iff.rfl
    · exact Iff.rfl
    simp only [onto]
    rcases dollar_ W fname nargs (posOf kwlist) i l' s' with y' | ⟨l', s'⟩ | ⟨l', s'⟩
    · exact Iff.rfl
    · exact Iff.rfl
    simp only []
    rcases param_ W fname msg nargs (posOf kwlist) kwlist.length kwargs kwnames stack (stack.drop nargs) i name l' s' with y' | ⟨l', s'⟩ | ⟨l', s'⟩
    · exact Iff.rfl
    · exact Iff.rfl
    exact ih _ _ _
theorem names_eq (format : T) : names_ format = (nameOf format, messageOf format) := by
  have key : ∀ (c : Char) (f : T), after_ c f = if c ∈ f then some ((f.dropWhile (· ≠ c)).drop 1) else none := fun c f => by
    unfold after_; rw [← List.drop_one]
  unfold names_ nameOf messageOf
  simp only [key]
  by_cases h : ':' ∈ format <;> simp [h]
theorem keywords_iff (format : T) (va : List (VA O)) (s : St O S) (y : Bool × St O S) : KeywordsAt W stack nargs kwargs kwnames kwlist format va s y ↔ y = vgetargskeywordsImpl_ W stack nargs kwargs kwnames format kwlist va s := by
  unfold KeywordsAt vgetargskeywordsImpl_
  rw [names_eq, scan_eq]
  simp only []
  by_cases h : [] ∈ kwlist.dropWhile (· = [])
  · rw [if_pos h]; exact ⟨fun q => q.1 h, fun q => ⟨fun _ => q, fun q2 => absurd h q2⟩⟩
  rw [if_neg h]
  refine Iff.trans ⟨fun q => q.2 h, fun q => ⟨fun q2 => absurd q2 h, fun _ => q⟩⟩ ?_
  have e : ∀ A B : Prop, ((8 < kwlist.length → W.alloc (kwlist.length * 16) s = false → A) ∧ (kwlist.length ≤ 8 ∨ W.alloc (kwlist.length * 16) s = true → B)) ↔
      ((8 < kwlist.length ∧ W.alloc (kwlist.length * 16) s = false → A) ∧ (¬(8 < kwlist.length ∧ W.alloc (kwlist.length * 16) s = false) → B)) := fun A B => by
    by_cases a : 8 < kwlist.length <;> cases W.alloc (kwlist.length * 16) s <;> simp [a] <;> omega
  rw [e]
  refine branch (y = ·) (8 < kwlist.length ∧ W.alloc (kwlist.length * 16) s = false) _ Iff.rfl (fun _ => Iff.rfl) (fun _ => ?_)
  have step : ∀ k : Nat, ((kwlist.length < nargs + k → y = (false, s.format "TypeError" (atMostText (nameOf format) kwlist.length nargs (nargs + k)))) ∧ (nargs + k ≤ kwlist.length →
      Params W stack nargs kwargs kwnames (nameOf format) (messageOf format) kwlist y kwlist 0 ⟨⟨format, va, []⟩, none, none, false, k⟩ s)) ↔
      y = if kwlist.length < nargs + k then cleanreturn_ W.toWorld false [] (atMost_ (nameOf format) kwlist.length nargs k s) else
        (match loop_ W (nameOf format) (messageOf format) nargs (posOf kwlist) kwlist.length kwargs kwnames stack (stack.drop nargs) 0 kwlist ⟨⟨format, va, []⟩, none, none, false, k⟩ s with
          | .inl y => y | .inr (i, l, s) => rest_ W stack nargs kwargs kwnames (nameOf format) kwlist i l s) := fun k => by
    refine branch (y = ·) _ _ Nat.not_lt.symm (fun _ => ?_) (fun _ => params_iff ..)
    rw [atMost_eq]; exact Iff.rfl
  cases kwargs <;> cases kwnames <;> exact step _
theorem checked_iff (n : Nat) (line : String) (hl : ':' :: nat n = cs line) (args kw : Option O) (format : Option T) (l : Option (List T)) (va : List (VA O)) (s : St O S) (y : Bool × St O S) :
    CallAt W line args kw format l va s y ↔ y = checked_ W n args kw format l va s := by
  have bad : (false, badCall W.toWorld n s) = (false, s.format "SystemError" (W.file ++ cs line ++ cs ": bad argument to internal function")) := by
    rw [← hl]; simp [badCall]
  unfold CallAt checked_
  rw [bad]
  rcases args with _ | a
  · simp
  rcases format with _ | f
  · simp
  rcases l with _ | l
  · simp
  have e : ((∃ a', some a = some a' ∧ W.isTuple a' s = true) ∧ (∀ d, kw = some d → W.isDict d s = true) ∧ some f ≠ none ∧ some l ≠ none) ↔ ¬(W.isTuple a s = false ∨ kw.any (fun d => !W.isDict d s) = true) := by
    cases kw <;> simp
  simp only [e, Classical.not_not]
  have e2 : (∀ a' f' l', ¬(W.isTuple a s = false ∨ kw.any (fun d => !W.isDict d s) = true) → some a = some a' → some f = some f' → some l = some l' → KeywordsAt W (W.items a' s) (W.items a' s).length kw none l' f' va s y) ↔
      (¬(W.isTuple a s = false ∨ kw.any (fun d => !W.isDict d s) = true) → KeywordsAt W (W.items a s) (W.items a s).length kw none l f va s y) :=
    ⟨fun h q => h _ _ _ q rfl rfl rfl, fun h a' f' l' q r1 r2 r3 => (by cases r1; cases r2; cases r3; exact h q)⟩
  rw [e2]
  exact branch (y = ·) _ _ Iff.rfl (fun _ => Iff.rfl) (fun _ => keywords_iff ..)
def ArrayAt (args : Option (List O)) (nargs : Nat) (kwnames : Option O) (format : Option T) (kwlist : Option (List T)) (va : List (VA O)) (s : St O S) (y : Bool × St O S) : Prop :=
  let good := (args = none → nargs = 0) ∧ (∀ n, kwnames = some n → W.isTuple n s = true) ∧ format ≠ none ∧ kwlist ≠ none
  (¬good → y = (false, s.format "SystemError" (W.file ++ cs ":160: bad argument to internal function"))) ∧
  ∀ f l, good → format = some f → kwlist = some l → KeywordsAt W (args.getD []) nargs none kwnames l f va s y
theorem array_iff (args : Option (List O)) (format : Option T) (l : Option (List T)) (va : List (VA O)) (s : St O S) (y : Bool × St O S) :
    ArrayAt W args nargs kwnames format l va s y ↔ y = parseArrayAndKeywords_ W args nargs kwnames format l va s := by
  have bad : (false, badCall W.toWorld 160 s) = (false, s.format "SystemError" (W.file ++ cs ":160: bad argument to internal function")) := by
    rw [show cs ":160: bad argument to internal function" = ':' :: (nat 160 ++ cs ": bad argument to internal function") by decide +kernel]; simp [badCall]
  unfold ArrayAt parseArrayAndKeywords_
  rw [bad]
  rcases format with _ | f
  · simp
  rcases l with _ | l
  · simp
  have e : ((args = none → nargs = 0) ∧ (∀ n, kwnames = some n → W.isTuple n s = true) ∧ some f ≠ none ∧ some l ≠ none) ↔ ¬((args.isNone = true ∧ nargs ≠ 0) ∨ kwnames.any (fun n => !W.isTuple n s) = true) := by
    cases kwnames <;> cases args <;> simp
  simp only [e, Classical.not_not]
  have e2 : (∀ f' l', ¬((args.isNone = true ∧ nargs ≠ 0) ∨ kwnames.any (fun n => !W.isTuple n s) = true) → some f = some f' → some l = some l' → KeywordsAt W (args.getD []) nargs none kwnames l' f' va s y) ↔
      (¬((args.isNone = true ∧ nargs ≠ 0) ∨ kwnames.any (fun n => !W.isTuple n s) = true) → KeywordsAt W (args.getD []) nargs none kwnames l f va s y) :=
    ⟨fun h q => h _ _ q rfl rfl, fun h f' l' q r2 r3 => (by cases r2; cases r3; exact h q)⟩
  rw [e2]
  exact branch (y = ·) _ _ Iff.rfl (fun _ => Iff.rfl) (fun _ => keywords_iff ..)
end
end
theorem law : Law fns where
  skip f va n _ h := skip_law f va n h
  scan l s := by
    simp only [fns, scan_eq]
    by_cases h : [] ∈ l.dropWhile (· = [])
    · rw [if_pos h]; exact ⟨fun _ => rfl, fun q => absurd h q⟩
    · rw [if_neg h]; exact ⟨fun q => absurd q h, fun _ => rfl⟩
  kwtuple W l total pos s := kwtuple_law W l total pos s
  findStr W key s names kwstack := findStr_law W key s names kwstack
  strange W kwargs kwnames t f s := strange_law W kwargs kwnames t f s
  impl W stack nargs kwargs kwnames format kwlist va s _ := (keywords_iff ..).2 rfl
  keywords W args kwargs format kwlist va s _ := (keywords_iff ..).2 rfl
  parse W args kw format kwlist va s _ := (checked_iff W 1435 _ (by decide +kernel) ..).2 rfl
  parseSizeT W args kw format kwlist va s _ := (checked_iff W 1459 _ (by decide +kernel) ..).2 rfl
  va W args kw format kwlist va s _ := (checked_iff W 1485 _ (by decide +kernel) ..).2 rfl
  vaSizeT W args kw format kwlist va s _ := (checked_iff W 1510 _ (by decide +kernel) ..).2 rfl
  array W args nargs kwnames format kwlist va s _ := (array_iff ..).2 rfl
end PyLean.CoreLibs.Gkw
