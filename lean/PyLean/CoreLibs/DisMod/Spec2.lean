import PyLean.CoreLibs.DisMod.Spec

/-! Lib/dis.py, CPython 3.15.2: what the functions of Code.lean have to do. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

variable {U : Type} (Q : W U)
/-- As an expression; only if this is a SyntaxError, or a subclass of it, as statements. -/
def TryCompileIs (i : U × PStr) (r : R U) : Prop := (∀ u, Q.compile i.1 i.2 "eval" = .ok u → r = .ok u) ∧
  ∀ e, Q.compile i.1 i.2 "eval" = .error e → (isSyntax e.1 = true → r = Q.compile i.1 i.2 "exec") ∧ (isSyntax e.1 = false → r = .error e)
theorem tryCompileE : OnlyP (TryCompileIs Q) (tryCompile Q) := by
  intro i r; unfold TryCompileIs tryCompile
  cases Q.compile i.1 i.2 "eval" with
  | ok u => simp
  | error e => obtain ⟨a, b⟩ := e; cases h : isSyntax a <;> simp [h]
/-- The first of the attributes that is there; the object itself if none is. The ones after it are not asked for. -/
def AttrIs (x : U) (l : List String) (r : R U) : Prop := ((∀ n ∈ l, Q.has x n = .ok false) ∧ r = .ok x) ∨
  ∃ p n t, l = p ++ n :: t ∧ (∀ m ∈ p, Q.has x m = .ok false) ∧ (Q.has x n = .ok true ∧ r = Q.get x n ∨ ∃ e, Q.has x n = .error e ∧ r = .error e)
theorem attrE (x : U) : OnlyP (AttrIs Q x) (firstAttr Q x) := by
  intro l
  induction l with
  | nil => intro r; simp [AttrIs, firstAttr]
  | cons n l ih =>
    intro r
    unfold firstAttr
    cases h : Q.has x n with
    | error e =>
      show _ ↔ r = .error e
      constructor
      · rintro (⟨h1, _⟩ | ⟨p, m, t, h1, h2, h3⟩)
        · have := h1 n (by simp); rw [h] at this; cases this
        · cases p with
          | nil => simp only [List.nil_append, List.cons.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
                   rcases h3 with ⟨h3, _⟩ | ⟨e', h3, h4⟩
                   · rw [h] at h3; cases h3
                   · rw [h] at h3; cases h3; exact h4
          | cons a p => simp only [List.cons_append, List.cons.injEq] at h1; have := h2 a (by simp); rw [← h1.1, h] at this; cases this
      · rintro rfl; exact .inr ⟨[], n, l, rfl, by simp, .inr ⟨e, h, rfl⟩⟩
    | ok b =>
      cases b with
      | true =>
        show _ ↔ r = Q.get x n
        constructor
        · rintro (⟨h1, _⟩ | ⟨p, m, t, h1, h2, h3⟩)
          · have := h1 n (by simp); rw [h] at this; cases this
          · cases p with
            | nil => simp only [List.nil_append, List.cons.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
                     rcases h3 with ⟨_, h3⟩ | ⟨e', h3, h4⟩
                     · exact h3
                     · rw [h] at h3; cases h3
            | cons a p => simp only [List.cons_append, List.cons.injEq] at h1; have := h2 a (by simp); rw [← h1.1, h] at this; cases this
        · intro e; exact .inr ⟨[], n, l, rfl, by simp, .inl ⟨h, e⟩⟩
      | false =>
        show _ ↔ r = firstAttr Q x l
        rw [← ih r]; unfold AttrIs
        constructor
        · rintro (⟨h1, h2⟩ | ⟨p, m, t, h1, h2, h3⟩)
          · exact .inl ⟨fun k hk => h1 k (by simp [hk]), h2⟩
          · cases p with
            | nil => simp only [List.nil_append, List.cons.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
                     rcases h3 with ⟨h3, _⟩ | ⟨e', h3, h4⟩ <;> rw [h] at h3 <;> cases h3
            | cons a p => simp only [List.cons_append, List.cons.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1; exact .inr ⟨p, m, t, rfl, fun k hk => h2 k (by simp [hk]), h3⟩
        · rintro (⟨h1, h2⟩ | ⟨p, m, t, h1, h2, h3⟩)
          · exact .inl ⟨fun k hk => by rcases List.mem_cons.1 hk with rfl | hk; exact h; exact h1 k hk, h2⟩
          · exact .inr ⟨n :: p, m, t, by rw [h1]; rfl, fun k hk => by rcases List.mem_cons.1 hk with rfl | hk; exact h; exact h2 k hk, h3⟩
/-- `__func__` first, if it is there; then of this the first of `__code__`, `gi_code`, `ag_code`, `cr_code`. -/
def UnwrapIs (x : U) (r : R U) : Prop := After (Q.has x "__func__") r fun b => After (if b then Q.get x "__func__" else .ok x) r fun y => AttrIs Q y ["__code__", "gi_code", "ag_code", "cr_code"] r
theorem unwrapE : OnlyP (UnwrapIs Q) (unwrap Q) := by
  intro x r; unfold UnwrapIs unwrap; simp only [attrE Q _ _ _, after_iff]
  cases Q.has x "__func__" with
  | error e => rfl
  | ok b => cases b <;> rfl
/-- What `unwrap` gives; a str of it is compiled under the name `<disassembly>`; it is the result if it has a `co_code`, and else a TypeError with the name of its type. -/
def GetCodeIs (x : U) (r : R U) : Prop := ∀ y, UnwrapIs Q x y → After y r fun y => ∀ z, (Q.isStr y = true → TryCompileIs Q (y, cs "<disassembly>") z) → (Q.isStr y = false → z = .ok y) →
  After z r fun z => After (Q.has z "co_code") r fun b => r = if b then .ok z else .error ("TypeError", "don't know how to disassemble " ++ String.ofList ((Q.tyName z).map Char.ofNat) ++ " objects")
theorem getCodeE : OnlyP (GetCodeIs Q) (getCode Q) := by
  intro x r; unfold GetCodeIs getCode; simp only [unwrapE Q _ _, tryCompileE Q _ _, forall_eq]
  have h : ∀ (y : U) (P : R U → Prop), (∀ z, (Q.isStr y = true → z = tryCompile Q (y, cs "<disassembly>")) → (Q.isStr y = false → z = .ok y) → P z) ↔ P (if Q.isStr y then tryCompile Q (y, cs "<disassembly>") else .ok y) := by
    intro y P; cases Q.isStr y <;> simp
  simp only [h, after_iff]
  cases unwrap Q x with
  | error e => rfl
  | ok y =>
    simp only [Bind.bind, Except.bind]; cases Q.isStr y <;> rfl

/-! ### `code_info` and `_get_code_array` -/

def numberedIs (title : String) (l r : List PStr) : Prop := (l = [] → r = []) ∧ (l ≠ [] → ∃ ls, r = cs title :: ls ∧ ls.length = l.length ∧ ∀ (k : Nat) s, l[k]? = some s → ls[k]? = some (rjust 4 (dec k) ++ cs ": " ++ s))
theorem numberedE (title : String) : OnlyP (numberedIs title) (section' title) := by
  intro l r; unfold numberedIs section' numbered
  by_cases h : l = []
  · simp [h]
  · simp only [h, false_implies, true_and, ne_eq, not_false_eq_true, true_implies, ite_true]
    constructor
    · rintro ⟨ls, rfl, h1, h2⟩
      congr 1; apply List.ext_getElem?; intro k
      cases hk : l[k]? with
      | none => rw [List.getElem?_eq_none (by rw [h1]; exact List.getElem?_eq_none_iff.1 hk)]; simp [hk]
      | some s => rw [h2 k s hk]; simp [hk]
    · rintro rfl; exact ⟨_, rfl, by simp, fun k s hk => by simp [hk]⟩
/-- Eight lines, and then the sections that are not empty, with a line feed between two lines. The first constant whose repr raises ends it. -/
def InfoIs (rep : U → R PStr) (c : Code U) (r : R PStr) : Prop := ∀ k, StopIs rep none c.consts k → (∀ e, k.2 = some e → r = .error e) ∧ (k.2 = none → ∃ s1 s2 s3 s4 s5 fl, numberedIs "Constants:" k.1 s1 ∧ numberedIs "Names:" c.names s2 ∧
  numberedIs "Variable names:" c.varnames s3 ∧ numberedIs "Free variables:" c.freevars s4 ∧ numberedIs "Cell variables:" c.cellvars s5 ∧ FlagsIs c.flags fl ∧
  r = .ok (join (cs "\n") ([cs "Name:              " ++ c.name, cs "Filename:          " ++ c.filename, cs "Argument count:    " ++ dec c.argcount, cs "Positional-only arguments: " ++ dec c.posonly, cs "Kw-only arguments: " ++ dec c.kwonly,
    cs "Number of locals:  " ++ dec c.nlocals, cs "Stack size:        " ++ dec c.stacksize, cs "Flags:             " ++ fl] ++ s1 ++ s2 ++ s3 ++ s4 ++ s5)))
theorem reprs_eq (rep : U → R PStr) (l : List U) : reprs rep l = (let k := mapStop rep none l; match k.2 with | some e => .error e | none => .ok k.1) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    unfold reprs mapStop
    cases rep u with
    | error e => rfl
    | ok s => show (do pure (s :: (← reprs rep l)) : R (List PStr)) = _
              rw [ih]; dsimp only [Gen.cons]; cases (mapStop rep none l).2 <;> rfl
theorem infoE (rep : U → R PStr) : OnlyP (InfoIs rep) (codeInfo rep) := by
  intro c r; unfold InfoIs codeInfo
  simp only [stopE _ _ _ _, numberedE _ _ _, flagsE _ _, forall_eq, exists_eq_left, reprs_eq]
  cases (mapStop rep none c.consts).2 with
  | some e => obtain ⟨a, b⟩ := e; simp [Bind.bind, Except.bind]
  | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies]
            show _ ↔ r = .ok _
            simp only [List.append_assoc]
            exact ⟨by rintro ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, h⟩; exact h, fun h => ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, h⟩⟩
def CodeInfoIs (x : U) (r : R PStr) : Prop := ∀ c, GetCodeIs Q x c → After c r fun c => InfoIs Q.rep (Q.code c) r
theorem codeInfoE : OnlyP (CodeInfoIs Q) (codeInfoOf Q) := by
  intro x r; unfold CodeInfoIs codeInfoOf; simp only [getCodeE Q _ _, forall_eq, infoE _ _ _, after_iff]
/-- One text is printed, that of `code_info`. -/
def ShowIs (x : U) (r : Text) : Prop := ∀ s, CodeInfoIs Q x s → AfterT s r fun s => r = ([s], none)
theorem showE : OnlyP (ShowIs Q) (showCode Q) := by
  intro x r; unfold ShowIs showCode; simp only [codeInfoE Q _ _, forall_eq, afterT_iff]; cases codeInfoOf Q x <;> rfl

def pairsOf : List Nat → List (Nat × Nat)
  | a :: b :: l => (a, b) :: pairsOf l
  | _ => []
/-- The opcode and the argument at the code unit `i` of the adaptive code: those of the executor there, if the opcode is ENTER_EXECUTOR (254) and there is one. A ValueError or a RuntimeError of `get_executor` counts as none; another exception passes. -/
def UnitIs (c : Code U) (i : Nat × Nat × Nat) (r : R (List Nat)) : Prop := (i.2.1 ≠ 254 → r = .ok [i.2.1, i.2.2]) ∧ (i.2.1 = 254 → match (c.exec.lookup (2 * i.1)).getD (.ok none) with
  | .error e => (e.1 = "ValueError" ∨ e.1 = "RuntimeError" → r = .ok [254, i.2.2]) ∧ (¬ (e.1 = "ValueError" ∨ e.1 = "RuntimeError") → r = .error e)
  | .ok none => r = .ok [254, i.2.2]
  | .ok (some (o, a)) => After (toByte o) r fun o => After (toByte a) r fun a => r = .ok [o, a])
/-- `co_code`, or the adaptive code with each unit so replaced. -/
def CodeArrayIs (i : Code U × Bool) (r : R (List Nat)) : Prop := (i.2 = false → r = .ok i.1.code) ∧ (i.2 = true → ∃ f g, (OnlyP (UnitIs i.1) f) ∧ StopIs f none ((pairsOf i.1.adaptive).mapIdx fun k p => (k, p)) g ∧
  (∀ e, g.2 = some e → r = .error e) ∧ (g.2 = none → r = .ok g.1.flatten))
def unitR (c : Code U) (i : Nat × Nat × Nat) : R (List Nat) := do let u ← unitOf c (2 * i.1) i.2.1 i.2.2; pure u.1
theorem unitE (c : Code U) : OnlyP (UnitIs c) (unitR c) := by
  rintro ⟨i, op, a⟩ r
  unfold UnitIs unitR unitOf; dsimp only
  by_cases h : op = 254
  · subst h
    simp only [ne_eq, not_true, false_implies, true_implies, true_and, show (254 = Tab.ENTER_EXECUTOR) = True from eq_true rfl, ite_true]
    cases (c.exec.lookup (2 * i)).getD (.ok none) with
    | error e =>
      dsimp only; unfold swallowed
      by_cases h : e.1 = "ValueError" ∨ e.1 = "RuntimeError"
      · simp [h, Bind.bind, Except.bind, pure, Except.pure]
      · simp only [h, false_implies, true_and, not_false_eq_true, true_implies, decide_false, Bool.false_eq_true, ite_false]; rfl
    | ok o => cases o with
      | none => rfl
      | some p => obtain ⟨o, b⟩ := p
                  simp only [after_iff]
                  show _ ↔ r = (do let u ← (do let o ← toByte o; let a ← toByte b; pure ([o, a], true)); pure u.1)
                  cases toByte o with
                  | error e => rfl
                  | ok o => cases toByte b <;> rfl
  · simp only [ne_eq, h, not_false_eq_true, true_implies, false_implies, and_true, show (op = Tab.ENTER_EXECUTOR) = False from eq_false h, ite_false]; rfl
theorem unitOf_same (c : Code U) (i op a : Nat) (u : List Nat) (h : unitOf c i op a = .ok (u, false)) : u = [op, a] := by
  unfold unitOf at h; split at h
  · revert h
    cases (c.exec.lookup i).getD (.ok none) with
    | error e => dsimp only; split
                 · intro h; cases h; rfl
                 · intro h; cases h
    | ok o => cases o with
      | none => intro h; cases h; rfl
      | some p => obtain ⟨o, b⟩ := p; intro h
                  have h : (do let o ← toByte o; let a ← toByte b; pure ([o, a], true) : R (List Nat × Bool)) = _ := h
                  cases ho : toByte o with
                  | error e => rw [ho] at h; cases h
                  | ok o' => cases hb : toByte b with
                    | error e => rw [ho, hb] at h; cases h
                    | ok b' => rw [ho, hb] at h; cases h
  · cases h; rfl
theorem units_eq (c : Code U) : ∀ (l : List Nat) (k : Nat), l.length % 2 = 0 → (match unitsGo c (2 * k) l with
    | .error e => (mapStop (unitR c) none ((pairsOf l).mapIdx fun j p => (k + j, p))).2 = some e
    | .ok u => (mapStop (unitR c) none ((pairsOf l).mapIdx fun j p => (k + j, p))).2 = none ∧ u.1 = (mapStop (unitR c) none ((pairsOf l).mapIdx fun j p => (k + j, p))).1.flatten ∧ (u.2 = false → u.1 = l))
  | [], k, _ => by simp [unitsGo, pairsOf, mapStop]
  | [_], k, h => by simp at h
  | op :: a :: l, k, h => by
    have ih := units_eq c l (k + 1) (by simp at h; omega)
    unfold unitsGo pairsOf
    rw [List.mapIdx_cons]
    unfold mapStop
    have hu : unitR c (k + 0, op, a) = (do let u ← unitOf c (2 * k) op a; pure u.1) := rfl
    rw [hu]
    cases ho : unitOf c (2 * k) op a with
    | error e => rfl
    | ok u =>
      obtain ⟨u, b⟩ := u
      show (match (do let r ← unitsGo c (2 * k + 2) l; pure (u ++ r.1, b || r.2) : R (List Nat × Bool)) with | .error e => _ | .ok u => _)
      rw [show 2 * k + 2 = 2 * (k + 1) by omega]
      have e : (fun j (p : Nat × Nat) => (k + (j + 1), p)) = fun j p => (k + 1 + j, p) := by funext j p; congr 1; omega
      rw [e]
      cases hr : unitsGo c (2 * (k + 1)) l with
      | error e => rw [hr] at ih; exact ih
      | ok r =>
        rw [hr] at ih; obtain ⟨h1, h2, h3⟩ := ih
        refine ⟨h1, ?_, fun hb => ?_⟩
        · show u ++ r.1 = u ++ _; rw [h2]
        · have hb : (b || r.2) = false := hb
          rw [Bool.or_eq_false_iff] at hb; obtain ⟨rfl, hb⟩ := hb
          show u ++ r.1 = _; rw [h3 hb, unitOf_same c _ _ _ _ ho]; rfl
/-- For adaptive code of whole code units, which every code object has. -/
theorem codeArrayE (i : Code U × Bool) (he : i.1.adaptive.length % 2 = 0) (r : R (List Nat)) : CodeArrayIs i r ↔ r = codeArray i := by
  obtain ⟨c, b⟩ := i
  unfold CodeArrayIs codeArray; dsimp only
  cases b with
  | false => simp
  | true =>
    simp only [reduceCtorEq, false_implies, true_and, true_implies, ite_true]
    have h := units_eq c c.adaptive 0 he
    simp only [Nat.zero_add, Nat.mul_zero] at h
    have key : (∃ f g, OnlyP (UnitIs c) f ∧ StopIs f none ((pairsOf c.adaptive).mapIdx fun k p => (k, p)) g ∧ (∀ e, g.2 = some e → r = .error e) ∧ (g.2 = none → r = .ok g.1.flatten)) ↔
        ((∀ e, (mapStop (unitR c) none ((pairsOf c.adaptive).mapIdx fun k p => (k, p))).2 = some e → r = .error e) ∧ ((mapStop (unitR c) none ((pairsOf c.adaptive).mapIdx fun k p => (k, p))).2 = none → r = .ok (mapStop (unitR c) none ((pairsOf c.adaptive).mapIdx fun k p => (k, p))).1.flatten)) := by
      constructor
      · rintro ⟨f, g, h1, h2, h3⟩
        have hf : f = unitR c := funext fun i => (unitE c i _).1 ((h1 i _).2 rfl)
        subst hf; rw [← (stopE _ _ _ _).1 h2]; exact h3
      · intro h; exact ⟨_, _, unitE c, (stopE _ _ _ _).2 rfl, h⟩
    rw [key]
    cases hu : unitsGo c 0 c.adaptive with
    | error e => rw [hu] at h; dsimp only at h; rw [h]; obtain ⟨a, b⟩ := e; simp [Bind.bind, Except.bind]
    | ok u =>
      rw [hu] at h; obtain ⟨h1, h2, h3⟩ := h
      rw [h1, ← h2]
      simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies]
      show _ ↔ r = .ok (if ¬ u.2 = true then c.adaptive else u.1)
      cases hb : u.2 with
      | false => simp [h3 hb]
      | true => simp
end PyLean.CoreLibs.DisMod
