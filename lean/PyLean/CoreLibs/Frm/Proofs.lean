import PyLean.CoreLibs.Frm.Laws
import PyLean.CoreLibs.Flp.Proofs

/-! The laws of Frm hold for the functions as they are written. -/

namespace PyLean.CoreLibs.Frm
open PyLean.CoreLibs.Flp (Exc T cs num and_pow bit4 bit6)

variable {O S : Type} [DecidableEq O]
theorem bit7 (n : Nat) : (n &&& 0x80 ≠ 0) ↔ n.testBit 7 = true := and_pow n 7
theorem bit4' (n : Nat) : (n &&& 0x10 ≠ 0) ↔ n.testBit 4 = true := and_pow n 4

section
variable (W : World O S)
theorem getval_eq (r : IFr O) (i : Nat) (s : St O S) : getval_ W r i s = value W r i s := by
  unfold getval_ value
  cases r.fast.getD i none with
  | none => rfl
  | some v =>
    simp only [bit6, Option.bind_some]
theorem hiddenLoop (r : IFr O) (s : St O S) : ∀ n i, hiddenLoop_ W r s n i = true ↔ ∃ j, i ≤ j ∧ j < i + n ∧ ((W.kinds r.code).getD j 0).testBit 4 = true ∧ value W r j s ≠ none := by
  intro n; induction n with
  | zero => intro i; simp [hiddenLoop_]; intro j h1 h2; omega
  | succ n ih =>
    intro i
    have step : (∃ j, i ≤ j ∧ j < i + (n + 1) ∧ ((W.kinds r.code).getD j 0).testBit 4 = true ∧ value W r j s ≠ none) ↔ (((W.kinds r.code).getD i 0).testBit 4 = true ∧ value W r i s ≠ none) ∨ ∃ j, i + 1 ≤ j ∧ j < i + 1 + n ∧ ((W.kinds r.code).getD j 0).testBit 4 = true ∧ value W r j s ≠ none := by
      constructor
      · rintro ⟨j, a, b, c⟩
        by_cases e : j = i
        · subst e; exact .inl c
        · exact .inr ⟨j, by omega, by omega, c⟩
      · rintro (c | ⟨j, a, b, c⟩)
        · exact ⟨i, by omega, by omega, c⟩
        · exact ⟨j, by omega, by omega, c⟩
    rw [step, ← ih (i + 1)]
    have u : hiddenLoop_ W r s (n + 1) i = if (W.kinds r.code).getD i 0 &&& 0x10 ≠ 0 then (if (getval_ W r i s).isSome = true then true else hiddenLoop_ W r s n (i + 1)) else hiddenLoop_ W r s n (i + 1) := rfl
    rw [u]; simp only [bit4', getval_eq]
    generalize hiddenLoop_ W r s n (i + 1) = z
    generalize ((W.kinds r.code).getD i 0).testBit 4 = c
    cases c <;> cases value W r i s <;> simp
theorem hidden_iff (f : O) (s : St O S) : hasHidden_ W f s = true ↔ Hiding W (s.ifr f) s := by
  unfold hasHidden_ Hiding; rw [hiddenLoop]; simp
theorem proxied_iff (f : O) (s : St O S) : Proxied W (s.ifr f) s ↔ ¬(W.optimized (s.ifr f).code = false ∧ hasHidden_ W f s = false) := by
  unfold Proxied; rw [← hidden_iff]
  cases W.optimized (s.ifr f).code <;> cases hasHidden_ W f s <;> simp
theorem dictOf_ok (f : O) (s : St O S) : (∀ d, (s.ifr f).locals = some d → dictOf_ W f s = (.ok (.obj d), s)) ∧ ((s.ifr f).locals = none → dictOf_ W f s = after (W.newDict s) fun d s' => (.ok (.obj d), s'.onFrame f fun r => { r with locals := some d })) := by
  constructor
  · intro d h; simp only [dictOf_, h]
  · intro h; simp only [dictOf_, h, after]; rcases W.newDict s with ⟨_ | _, _⟩ <;> rfl
theorem locals_ok (o : O) (s : St O S) : Locals W o s (localsGet_ W o s) := by
  have e := proxied_iff W (s.objs o).frame s
  refine ⟨fun h => if_neg (e.1 h), fun h => ?_⟩
  have p : localsGet_ W o s = dictOf_ W (s.objs o).frame s := if_pos (Decidable.not_not.1 fun x => h (e.2 x))
  rw [p]; exact dictOf_ok W _ s
theorem on_on (s : St O S) (o : O) (g g' : FObj O → FObj O) : (s.onObj o g).onObj o g' = s.onObj o fun r => g' (g r) := by
  unfold St.onObj; congr; funext x; simp only [if_true]; split <;> rfl
theorem on_self (s : St O S) (o : O) (g : FObj O → FObj O) : (s.onObj o g).objs o = g (s.objs o) := by simp [St.onObj]
theorem of_on (s : St O S) (o : O) (g : FObj O → FObj O) (h : (g (s.objs o)).frame = (s.objs o).frame) : (s.onObj o g).of o = s.of o := by unfold St.of; rw [on_self, h]; rfl
theorem lineNumber_eq (o : O) (s : St O S) : lineNumber_ W o s = (shownLine W o s, keptLine W o s) := by
  have l0 : line_ W o s = lineOf W o s := by unfold line_ lineOf; rw [Int.mul_comm]
  unfold lineNumber_ shownLine keptLine
  by_cases a : (s.objs o).lineno = -1
  · have : ¬(0 : Int) < -1 := by decide
    simp only [a, if_true, this, if_false, true_and]
    have l1 : line_ W o (s.onObj o fun r => { r with lineno := line_ W o s }) = lineOf W o s := by unfold line_; rw [of_on]; exact l0; rfl
    by_cases b : line_ W o s < 0
    · have b' := b; rw [l0] at b'
      have m : max 0 (lineOf W o s) = 0 := by omega
      simp only [b, b', if_true, m]; rw [on_on]
    · have b' := b; rw [l0] at b'
      have m : max 0 (lineOf W o s) = lineOf W o s := by omega
      rw [if_neg b, if_neg b', m, l1, l0]; split <;> rfl
  · simp only [a, if_false, false_and, l0]; split <;> rfl
theorem unshown_iff (f : O) (s : St O S) : incomplete_ W f s = true ↔ Unshown W f s := by
  unfold incomplete_ Unshown; split
  · rename_i h; simp; exact .inl h
  · rename_i h; simp; intro a; omega
theorem first_none (s : St O S) : ∀ l : List O, (∀ f ∈ l, Unshown W f s) → firstComplete_ W s l = none := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons f l ih => intro h; unfold firstComplete_; rw [if_pos ((unshown_iff W f s).2 (h f (List.mem_cons_self ..)))]; exact ih fun g hg => h g (List.mem_cons_of_mem _ hg)
theorem first_some (s : St O S) (f : O) (l2 : List O) (hf : ¬Unshown W f s) : ∀ l1 : List O, (∀ g ∈ l1, Unshown W g s) → firstComplete_ W s (l1 ++ f :: l2) = some f := by
  intro l; induction l with
  | nil => intro _; simp only [List.nil_append, firstComplete_]; rw [if_neg fun h => hf ((unshown_iff W f s).1 h)]
  | cons g l ih => intro h; simp only [List.cons_append, firstComplete_]; rw [if_pos ((unshown_iff W g s).2 (h g (List.mem_cons_self ..)))]; exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
theorem object_eq (f : O) (s : St O S) : frameObject_ W f s = objectOf W f s := rfl
theorem getBack_ok (o : O) (s : St O S) : Back W o s (getBack_ W o s) id := by
  refine ⟨fun b h => by simp only [getBack_, h]; rfl, fun h => ⟨fun a => by simp only [getBack_, h, first_none W s _ a]; rfl, fun l1 f l2 e a b => ?_⟩⟩
  simp only [getBack_, h, e, first_some W s f l2 b l1 a, object_eq, after]
  rcases objectOf W f s with ⟨_ | _, _⟩ <;> rfl
theorem backGet_ok (o : O) (s : St O S) : Back W o s (backGet_ W o s) fun b => b.getD W.none := by
  obtain ⟨h1, h2⟩ := getBack_ok W o s
  refine ⟨fun b h => by simp only [backGet_, h1 b h]; rfl, fun h => ⟨fun a => by simp only [backGet_, (h2 h).1 a]; rfl, fun l1 f l2 e a b => ?_⟩⟩
  simp only [backGet_, (h2 h).2 l1 f l2 e a b, after]
  rcases objectOf W f s with ⟨_ | _, _⟩ <;> rfl
theorem drop_ok : ∀ (n : Nat) (l : List (Option O)), (dropLoop_ n l).length = l.length ∧ ∀ j, j < l.length → (j < n → (dropLoop_ n l)[j]? = some none) ∧ (n ≤ j → (dropLoop_ n l)[j]? = l[j]?) := by
  intro n; induction n with
  | zero => intro l; exact ⟨rfl, fun j _ => ⟨fun h => absurd h (by omega), fun _ => rfl⟩⟩
  | succ n ih =>
    intro l; obtain ⟨a, b⟩ := ih (l.set n none)
    rw [List.length_set] at a b
    refine ⟨a, fun j hj => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_cases e : j < n
      · exact (b j hj).1 e
      · have : j = n := by omega
        subst this; exact ((b j hj).2 (by omega)).trans (by simp [List.getElem?_set, hj])
    · exact ((b j hj).2 (by omega)).trans (List.getElem?_set_ne (by omega))
theorem fill_ok (a : Nat) : ∀ (c : List O) (i : Nat) (l : List (Option O)), (fillLoop_ a c i l).length = l.length ∧ ∀ j, j < l.length → (a + i ≤ j → j - (a + i) < c.length → (fillLoop_ a c i l)[j]? = some c[j - (a + i)]?) ∧ (¬(a + i ≤ j ∧ j - (a + i) < c.length) → (fillLoop_ a c i l)[j]? = l[j]?) := by
  intro c; induction c with
  | nil => intro i l; exact ⟨rfl, fun j _ => ⟨fun _ h => absurd h (by simp), fun _ => rfl⟩⟩
  | cons x c ih =>
    intro i l; obtain ⟨p, q⟩ := ih (i + 1) (l.set (a + i) (some x))
    rw [List.length_set] at p q
    refine ⟨p, fun j hj => ⟨fun h1 h2 => ?_, fun h => ?_⟩⟩
    · by_cases e : j = a + i
      · subst e
        refine ((q _ hj).2 (by omega)).trans ?_
        simp [List.getElem?_set, hj]
      · simp only [List.length_cons] at h2
        refine ((q j hj).1 (by omega) (by omega)).trans ?_
        have : j - (a + i) = (j - (a + (i + 1))) + 1 := by omega
        rw [this, List.getElem?_cons_succ]
    · simp only [List.length_cons] at h
      exact ((q j hj).2 (by omega)).trans (List.getElem?_set_ne (by omega))
theorem getVar_ok (f : O) (i : Nat) (s : St O S) : getVar_ W f i s = if ((W.kinds (s.ifr f).code).getD i 0).testBit 7 = true ∧ W.optimized (s.ifr f).code = false then none else some (found W (s.ifr f) i s) := by
  unfold getVar_ found; simp only [bit7, bit6]
  split
  · rfl
  · rename_i h
    congr 1
    cases q : (s.ifr f).sp with
    | none =>
      simp only [true_or, if_true, reduceCtorEq, false_and, exists_false, if_false]
      cases (s.ifr f).fast.getD i none with
      | none => simp
      | some v => by_cases a : ((W.kinds (s.ifr f).code).getD i 0).testBit 7 = true <;> by_cases b : ((W.kinds (s.ifr f).code).getD i 0).testBit 6 = true <;> simp only [a, b, if_true, if_false, true_or, false_or, true_and, false_and, Option.bind_some, Bool.false_eq_true]
    | some n =>
      by_cases g : n > i
      · have g' : ¬∃ m, some n = some m ∧ m ≤ i := by rintro ⟨m, e, l⟩; cases e; omega
        simp only [reduceCtorEq, false_or, Option.getD_some, g, if_true, g', if_false]
        cases (s.ifr f).fast.getD i none with
        | none => simp
        | some v => by_cases a : ((W.kinds (s.ifr f).code).getD i 0).testBit 7 = true <;> by_cases b : ((W.kinds (s.ifr f).code).getD i 0).testBit 6 = true <;> simp only [a, b, if_true, if_false, true_or, false_or, true_and, false_and, Option.bind_some, Bool.false_eq_true]
      · have g' : ∃ m, some n = some m ∧ m ≤ i := ⟨n, rfl, by omega⟩
        simp only [reduceCtorEq, false_or, Option.getD_some, g, if_false, g', if_true]
theorem missing_eq (name : O) (s : St O S) : missing_ W name s = after (W.repr name s) fun t s => (.error (.msg "NameError" (cs "variable " ++ t ++ cs " does not exist")), s) := by
  unfold missing_ after; rcases W.repr name s with ⟨_ | _, _⟩ <;> rfl
theorem varLoop_miss (f name : O) (s : St O S) : ∀ l : List (O × Nat), (∀ p ∈ l, W.text p.1 ≠ W.text name) → varLoop_ W f name s l = missing_ W name s := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons p l ih => intro h; obtain ⟨n, i⟩ := p; unfold varLoop_; rw [if_pos (h (n, i) (List.mem_cons_self ..))]; exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
theorem varLoop_hit (f name n : O) (i : Nat) (l2 : List (O × Nat)) (s : St O S) (hn : W.text n = W.text name) : ∀ l1 : List (O × Nat), (∀ p ∈ l1, W.text p.1 ≠ W.text name) → varLoop_ W f name s (l1 ++ (n, i) :: l2) = match found W (s.ifr f) i s with | none => missing_ W name s | some v => (.ok v, s) := by
  intro l; induction l with
  | nil =>
    intro _; simp only [List.nil_append, varLoop_, hn, ne_eq, not_true_eq_false, if_false, getVar_ok]
    by_cases c : ((W.kinds (s.ifr f).code).getD i 0).testBit 7 = true ∧ W.optimized (s.ifr f).code = false
    · have e : found W (s.ifr f) i s = none := if_pos c
      rw [if_pos c, e]
    · rw [if_neg c]; cases found W (s.ifr f) i s <;> rfl
  | cons p l ih => intro h; obtain ⟨m, j⟩ := p; simp only [List.cons_append, varLoop_]; rw [if_pos (h (m, j) (List.mem_cons_self ..))]; exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
end

theorem objs_init (W : World O S) (f : O) (s : St O S) : (initVars_ W f s).objs = s.objs := by unfold initVars_; dsimp only; split <;> (try split) <;> rfl
theorem law : Law fns where
  hasHidden W f s := hidden_iff W f s
  localsGet W o s := locals_ok W o s
  cLocals W o s := locals_ok W o s
  getLocals W f s := by
    have e := proxied_iff W f s
    refine ⟨fun h => ?_, fun h => ?_⟩
    · show getLocals_ W f s = _
      unfold getLocals_; rw [if_neg (e.1 h), object_eq]; unfold after; rcases objectOf W f s with ⟨_ | _, _⟩ <;> rfl
    have p : fns.getLocals W f s = dictOf_ W f s := if_pos (Decidable.not_not.1 fun x => h (e.2 x))
    rw [p]; exact dictOf_ok W _ s
  lineNumber W o s := lineNumber_eq W o s
  linenoGet W o s := by
    show linenoGet_ W o s = _
    unfold linenoGet_; rw [lineNumber_eq]; dsimp only
    by_cases h : shownLine W o s < 0
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]
  lastiGet o s := by show (_ → lastiGet_ o s = _) ∧ (_ → lastiGet_ o s = _); unfold lastiGet_; exact ⟨fun h => if_pos (by omega), fun h => by rw [if_neg (by omega)]; omega⟩
  getLasti o s := by show (_ → getLasti_ o s = _) ∧ (_ → getLasti_ o s = _); unfold getLasti_; exact ⟨fun h => if_pos h, fun h => by rw [if_neg (by omega)]; omega⟩
  globalsGet W o s := by show globalsGet_ W o s = _; unfold globalsGet_; cases (s.of o).globals <;> rfl
  cGlobals W o s := by show globalsGet_ W o s = _; unfold globalsGet_; cases (s.of o).globals <;> rfl
  cBuiltins W o s := by show builtinsGet_ W o s = _; unfold builtinsGet_; cases (s.of o).builtins <;> rfl
  builtinsGet W o s := by show builtinsGet_ W o s = _; unfold builtinsGet_; cases (s.of o).builtins <;> rfl
  getCode o s := rfl
  codeGet W o s := by show codeGet_ W o s = _; unfold codeGet_ after; rcases W.audit o s with ⟨_ | _, _⟩ <;> rfl
  generatorGet W o s := ⟨fun h => if_pos h, fun h => if_neg h⟩
  cGenerator W o s := ⟨fun h => if_pos h, fun h => if_neg h⟩
  getBack W o s := getBack_ok W o s
  backGet W o s := backGet_ok W o s
  isEntry W o s := by show isEntry_ W o s = true ↔ _; unfold isEntry_; cases W.prevs (s.objs o).frame <;> simp
  traceGet W o s := by show traceGet_ W o s = _; unfold traceGet_; cases (s.objs o).trace <;> rfl
  traceSet W o v s := by
    refine ⟨fun h => ?_, fun t h n => ?_⟩
    · show traceSet_ W o v s = _
      have : (if v = some W.none then none else v) = none := by rcases h with h | h <;> simp [h]
      unfold traceSet_; simp only [this]
      by_cases c : (s.objs o).trace = none
      · simp only [c, ne_eq, not_true_eq_false, if_false]
        congr 1; unfold St.onObj; cases s; congr; funext x; dsimp only at c ⊢; split
        · rename_i e; rw [e, ← c]
        · rfl
      · rw [if_pos fun x => c x.symm]; simp
    · subst h
      have : (if some t = some W.none then none else some t) = some t := if_neg (by simpa using n)
      refine ⟨fun h => ?_, fun h => ⟨fun k => ?_, fun k => ?_⟩⟩ <;> show traceSet_ W o (some t) s = _ <;> unfold traceSet_ <;> simp only [this]
      · rw [if_neg (by simp [h])]
      · rw [if_pos fun x => h x.symm, on_self]; simp [k]
      · rw [if_pos fun x => h x.symm, on_self]; simp [k]
  opcodesGet W o s := ⟨fun h => if_pos h, fun h => if_neg (by simp [h])⟩
  opcodesSet W o v s tf := by
    refine ⟨fun h1 h2 => if_pos (by simp [h1, h2]), fun h => ?_, fun h => ⟨fun k => ?_, fun k => ?_⟩⟩ <;> show opcodesSet_ W o v s = _ <;> unfold opcodesSet_ <;> subst h
    · rw [if_neg (by simp), if_neg fun x => tf x.symm]
    · rw [if_neg (by simp), if_pos rfl]; simp [on_self, k]
    · rw [if_neg (by simp), if_pos rfl]; simp [on_self, k]
  isSuspended o s := by show isSuspended_ o s = true ↔ _; unfold isSuspended_; split <;> simp [*]; omega
  tpClear o s := by
    obtain ⟨a, b⟩ := drop_ok ((s.of o).sp.getD 0) (s.of o).fast
    refine ⟨dropLoop_ ((s.of o).sp.getD 0) (s.of o).fast, ?_, a, fun j hj => b j (by rw [← a]; exact hj)⟩
    show tpClear_ o s = _
    unfold tpClear_; simp only [on_self]
    unfold St.onFrame; congr
  clear W o s := by
    refine ⟨fun h => ?_, fun h => ⟨fun g => ?_, fun g => ?_, fun g => ?_⟩, fun h h' => ?_⟩ <;> show clear_ W o s = _ <;> unfold clear_
    · rcases h with h | ⟨h, g⟩ <;> simp [h, *] <;> rfl
    · rw [if_pos h]; rcases g with g | g | g <;> simp [g] <;> rfl
    · rw [if_pos h]; simp only [g]; unfold after; rcases W.clearGen (s.of o).gen s with ⟨_ | _, _⟩ <;> rfl
    · rw [if_pos h]; simp [g]
    · simp [h, h']; rfl
  sizeof W o s := by show sizeof_ W o s = _; unfold sizeof_; omega
  repr W o s := by
    show repr_ W o s = _
    unfold repr_; rw [lineNumber_eq]; dsimp only
    have : (keptLine W o s).of o = s.of o := by unfold keptLine; split; exact of_on _ _ _ rfl; rfl
    rw [this]; unfold after
    rcases W.repr (W.filename (s.of o).code) (keptLine W o s) with ⟨_ | _, s1⟩
    · rfl
    · dsimp only; rcases W.str (W.cname (s.of o).code) s1 with ⟨_ | _, _⟩ <;> rfl
  newNoTrack W code data := rfl
  initFrame W code g b l := rfl
  new W code g l data s := by show new_ W code g l data s = _; unfold new_ after; rcases W.builtinsOf g s with ⟨_ | _, _⟩ <;> rfl
  initVars W f s := by
    show (_ → initVars_ W f s = s) ∧ ∀ c, _ → Copied W f c s (initVars_ W f s)
    unfold initVars_ Uncopied
    refine ⟨fun h => ?_, fun c h => ?_⟩
    · dsimp only; split
      · rfl
      · rename_i c hc; exact if_pos fun x => h c ⟨hc, x⟩
    · simp only [h.1]; rw [if_neg (Decidable.not_not.2 h.2)]
      obtain ⟨a, b⟩ := fill_ok ((W.names (s.ifr f).code).length - W.nfree (s.ifr f).code) (c.take (W.nfree (s.ifr f).code)) 0 (s.ifr f).fast
      refine ⟨_, ?_, a, ?_⟩
      · unfold St.onFrame; congr
      · intro r a' j hj
        obtain ⟨b1, b2⟩ := b j hj
        simp only [Nat.add_zero, List.length_take] at b1 b2
        refine ⟨fun h1 h2 => (b1 h1 h2).trans ?_, b2⟩
        rw [List.getElem?_take_of_lt]; exact Nat.lt_of_lt_of_le h2 (Nat.min_le_left ..)
  getVar W f i s := by
    show (getVar_ W f i s = none ↔ _) ∧ ∀ v, getVar_ W f i s = some v → _
    rw [getVar_ok]; split
    · rename_i h; exact ⟨⟨fun _ => h, fun _ => rfl⟩, fun v x => by cases x⟩
    · rename_i h; exact ⟨⟨fun x => (by cases x), fun x => absurd x h⟩, fun v x => by cases x; rfl⟩
  getVarNamed W o name s := by
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    have e : fns.getVarNamed W o name s = varLoop_ W (s.objs o).frame name (initVars_ W (s.objs o).frame s) (W.names ((initVars_ W (s.objs o).frame s).of o).code).zipIdx := by
      show getVarNamed_ W o name s = _
      unfold getVarNamed_; rw [if_neg (by simp [h])]; dsimp only; unfold St.of; rw [objs_init]
    show Named W o name (initVars_ W (s.objs o).frame s) _
    have f0 : ((initVars_ W (s.objs o).frame s).of o) = (initVars_ W (s.objs o).frame s).ifr (s.objs o).frame := by unfold St.of; rw [objs_init]
    rw [e]; refine ⟨fun a => ?_, fun i n hi ht hj => ?_⟩
    · rw [varLoop_miss, missing_eq]
      intro p hp; exact a p.1 (List.mem_of_getElem? ((Flp.mem_places ..).1 hp))
    · obtain ⟨l1, l2, z, k⟩ := Flp.split_places _ _ _ hi
      rw [z, varLoop_hit W _ name n i l2 _ ht l1 fun p hp => hj p.2 p.1 (k p hp).1 (k p hp).2, ← f0]
      exact ⟨fun h => by rw [h]; exact missing_eq W name _, fun v h => by rw [h]⟩
  getVarString W o b s := by show getVarString_ W o b s = _; unfold getVarString_ after; rcases W.decode b s with ⟨_ | _, _⟩ <;> rfl
  fastToLocalsWithError _ _ := rfl
  fastToLocals _ _ := rfl
  localsToFast _ _ _ := rfl
  explain to := by
    show explain_ (-1) = _ ∧ explain_ (-2) = _ ∧ (_ → (_ → explain_ to = _) ∧ (_ → explain_ to = _) ∧ (_ → explain_ to = _) ∧ (_ → explain_ to = _))
    refine ⟨rfl, rfl, fun h => ?_⟩
    have a : to ≠ -1 := by omega
    have b : to ≠ -2 := by omega
    unfold explain_; rw [if_neg a, if_neg b]
    generalize to % 8 = m
    refine ⟨fun e => by subst e; rfl, fun e => by subst e; rfl, fun e => ?_, fun e => by subst e; rfl⟩
    rcases e with e | e <;> subst e <;> rfl
end PyLean.CoreLibs.Frm
