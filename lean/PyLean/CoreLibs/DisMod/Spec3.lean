import PyLean.CoreLibs.DisMod.Spec2

/-! Lib/dis.py, CPython 3.15.2: `get_instructions`, `disassemble`, `dis`, `distb`, `Bytecode` and `main`: what they have to do. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

variable {U : Type} (Q : W U)
/-- The resolver of a code object `c` with the labels `L`: its constants, names and local variables; the k-th offset of `L` has the label k + 1. -/
def ResIs (c : Code U) (L : List Int) (q : Res U) : Prop := q.consts = some c.consts ∧ q.names = some c.names ∧ q.vars = some c.locals ∧ q.labels = L.mapIdx fun k x => (x, (k : Int) + 1)
theorem resE (c : Code U) (L : List Int) (q : Res U) : ResIs c L q ↔ q = resOf c L := by
  obtain ⟨a, b, d, e⟩ := q; simp [ResIs, resOf, mapOf]
/-- `original_code` is `co_code`, the code that is shown is `a`, `starts` are the lines, `off` is added to them; the positions are those of the code object. -/
def cfg (c : Code U) (a : List Nat) (starts : List (Nat × Option Int)) (off : Int) (q : Res U) : GC U := { code := a, starts := some starts, off := off, poss := c.poss, orig := c.code, res := some q }
/-- The generator over the adaptive or the plain code; the labels are those of the jumps alone. With `first_line` its difference from `co_firstlineno` is added to all lines. -/
def GetInstrsIs (i : U × Option Int × Bool) (r : R (Gen (Instr U))) : Prop := ∀ x, GetCodeIs Q i.1 x → After x r fun x => ∀ L, LabelsMapIs ((Q.code x).code, []) L → After L r fun L =>
  After (codeArray (Q.code x, i.2.2)) r fun a => ∀ q, ResIs (Q.code x) L q → ∀ g, GenIs Q.rep (cfg (Q.code x) a (startsOf (Q.code x)) (match i.2.1 with | some n => n - (Q.code x).firstline | none => 0) q) g → r = .ok g
theorem getInstrsE : OnlyP (GetInstrsIs Q) (getInstrs Q) := by
  intro i r; unfold GetInstrsIs getInstrs
  simp only [getCodeE Q _ _, labelsMapE _ _, resE _ _ _, genE _ _ _, forall_eq, after_iff]; rfl
/-- AssertionError without a formatter or a resolver; else the instructions are printed. -/
def DisBytesIs (rep : U → R PStr) (i : GC U × Int × List ((Int × Int × Int) × Entry) × Option Fmt) (r : Text) : Prop := (i.2.2.2 = none ∨ i.1.res = none → r = ([], some ("AssertionError", ""))) ∧
  ∀ f q, i.2.2.2 = some f → i.1.res = some q → ∀ g, GenIs rep i.1 g → PrintIs (f, i.2.1, i.2.2.1, g) r
theorem disBytesE (rep : U → R PStr) : OnlyP (DisBytesIs rep) (disBytes rep) := by
  rintro ⟨g, l, es, f⟩ r; unfold DisBytesIs disBytes; dsimp only
  simp only [genE _ _ _, forall_eq, printE _ _]
  cases f with
  | none => simp
  | some f => cases h : g.res <;> simp
/-- The numbers of the labels of the entries. -/
def LabeledIs (L : List Int) (es : List Entry) (r : List ((Int × Int × Int) × Entry)) : Prop := r = es.map fun e => ((labelNo L e.start, labelNo L e.stop, labelNo L e.target), e)
/-- The columns: the source is as wide as the positions or the lines need, and 0 wide if there are none; the offset is as wide as `n - 2` and four digits at least, if it is wanted; the label is four wider than the number of the labels. -/
def FmtIs (o : Opts) (c : Code U) (starts : List (Nat × Option Int)) (n : Nat) (L : List Int) (f : Fmt) : Prop := ∃ w, (o.positions = true → PosWidthIs c.poss w) ∧ (o.positions = false → WidthIs (some (starts.map (·.2))) w) ∧
  f = { lineW := w, offW := if o.offsets then (dec (max ((n : Int) - 2) 9999)).length else 0, labW := 4 + (dec L.length).length, caches := o.caches, positions := o.positions }
def fmtOf (o : Opts) (c : Code U) (starts : List (Nat × Option Int)) (n : Nat) (L : List Int) : Fmt := { lineW := srcWidth o c starts, offW := offWidth o.offsets n, labW := 4 + (dec L.length).length, caches := o.caches, positions := o.positions }
theorem fmtE (o : Opts) (c : Code U) (starts : List (Nat × Option Int)) (n : Nat) (L : List Int) (f : Fmt) : FmtIs o c starts n L f ↔ f = fmtOf o c starts n L := by
  unfold FmtIs fmtOf srcWidth offWidth; simp only [posWidthE _ _, widthE _ _]
  cases o.positions <;> simp
/-- The table, the labels of jumps and entries, the code that is shown; then the instructions, the one at `lasti` marked, and the table. The lines are those of the code object. -/
def DisassembleIs (i : U × Int × Opts) (r : Text) : Prop := ∀ es, TableIs (Q.code i.1).exctable es → ∀ L, LabelsMapIs ((Q.code i.1).code, es) L → AfterT L r fun L => AfterT (codeArray (Q.code i.1, i.2.2.adaptive)) r fun a =>
  ∀ q, ResIs (Q.code i.1) L q → ∀ f, FmtIs i.2.2 (Q.code i.1) (startsOf (Q.code i.1)) (Q.code i.1).code.length L f → ∀ l, LabeledIs L es l → DisBytesIs Q.rep (cfg (Q.code i.1) a (startsOf (Q.code i.1)) 0 q, i.2.1, l, some f) r
theorem disassembleE : OnlyP (DisassembleIs Q) (disassemble Q) := by
  intro i r; unfold DisassembleIs disassemble LabeledIs
  simp only [tableE _ _, labelsMapE _ _, resE _ _ _, fmtE _ _ _ _ _ _, disBytesE _ _ _, forall_eq, afterT_iff]; rfl
/-- What is printed for a constant: nothing if it is no code; an empty line, its repr in a heading, and `rec` of it. -/
def ConstIs' (rec : U → Text) (x : U) (r : Text) : Prop := AfterT (Q.has x "co_code") r fun b => (b = false → r = ([], none)) ∧ (b = true → ∃ h, (∀ e, Q.rep x = .error e → h = ([[]], some e)) ∧ (∀ s, Q.rep x = .ok s → SeqIs [([[], cs "Disassembly of " ++ s ++ cs ":"], none), rec x] h) ∧ r = h)
def constText (rec : U → Text) (x : U) : Text := andThen (Q.has x "co_code") fun b => if b then (match Q.rep x with | .error e => ([[]], some e) | .ok s => Text.seq ([[], cs "Disassembly of " ++ s ++ cs ":"], none) (Text.seq (rec x) ([], none))) else ([], none)
theorem constTextE (rec : U → Text) : OnlyP (ConstIs' Q rec) (constText Q rec) := by
  intro x r; unfold ConstIs' constText; rw [← afterT_iff]
  unfold AfterT; refine and_congr Iff.rfl (forall_congr' fun b => imp_congr_right fun _ => ?_)
  cases b with
  | false => simp
  | true =>
    simp only [reduceCtorEq, false_implies, true_and, true_implies, ite_true, seqE _ _]
    cases Q.rep x with
    | error e => obtain ⟨a, b⟩ := e; simp
    | ok s => simp [seqAll]
theorem Text.nil_seq (t : Text) : Text.seq ([], none) t = t := rfl
theorem Text.seq_nil (t : Text) : Text.seq t ([], none) = t := by obtain ⟨a, b⟩ := t; cases b <;> simp [Text.seq]
theorem Text.seq_assoc (a b c : Text) : Text.seq (Text.seq a b) c = Text.seq a (Text.seq b c) := by
  obtain ⟨a, x⟩ := a; obtain ⟨b, y⟩ := b; cases x <;> cases y <;> simp [Text.seq]
theorem constsGo_eq (rec : U → Text) (l : List U) : constsGo Q rec l = seqAll (l.map (constText Q rec)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold constsGo; rw [List.map_cons]; unfold seqAll constText
    cases Q.has x "co_code" with
    | error e => rfl
    | ok b => cases b with
      | false => show constsGo Q rec l = Text.seq ([], none) _; rw [Text.nil_seq, ih]; rfl
      | true =>
        simp only [andThen, ite_true]
        cases Q.rep x with
        | error e => rfl
        | ok s => dsimp only; rw [ih, Text.seq_nil, Text.seq_assoc, ← Text.seq_assoc ([[]], none)]; rfl
/-- The code object itself, and then, unless `depth` is 0 or less, the code objects among its constants in their order, with a depth that is one less. `rec` prints one of them. -/
def RecIs (o : Opts) (rec : U → Option Int → Text) (i : U × Option Int) (r : Text) : Prop := ∀ t, DisassembleIs Q (i.1, -1, o) t → ((∃ d, i.2 = some d ∧ d ≤ 0) → r = t) ∧
  ((∀ d, i.2 = some d → 0 < d) → ∃ ts : List Text, ts.length = (Q.code i.1).consts.length ∧ (∀ (k : Nat) x, (Q.code i.1).consts[k]? = some x → ∃ s, ts[k]? = some s ∧ ConstIs' Q (fun y => rec y (i.2.map (· - 1))) x s) ∧ SeqIs (t :: ts) r)
theorem map_iff {α β : Type} (S : α → β → Prop) (f : α → β) (h : OnlyP S f) (l : List α) (ts : List β) : (ts.length = l.length ∧ ∀ (k : Nat) x, l[k]? = some x → ∃ s, ts[k]? = some s ∧ S x s) ↔ ts = l.map f := by
  constructor
  · rintro ⟨h1, h2⟩
    apply List.ext_getElem?; intro k
    cases hk : l[k]? with
    | none => rw [List.getElem?_eq_none (by rw [h1]; exact List.getElem?_eq_none_iff.1 hk)]; simp [hk]
    | some x => obtain ⟨s, h3, h4⟩ := h2 k x hk; rw [h3, (h _ _).1 h4]; simp [hk]
  · rintro rfl; exact ⟨by simp, fun k x hk => ⟨f x, by simp [hk], (h _ _).2 rfl⟩⟩
theorem recE (o : Opts) (n : Nat) : OnlyP (RecIs Q o (disRec Q o n)) fun i => disRec Q o (n + 1) i.1 i.2 := by
  rintro ⟨x, d⟩ r; unfold RecIs; dsimp only
  simp only [disassembleE Q _ _, forall_eq]
  rw [show disRec Q o (n + 1) x d = Text.seq (disassemble Q (x, -1, o)) (if (match d with | none => true | some d => decide (d > 0)) = true then constsGo Q (fun y => disRec Q o n y (d.map (· - 1))) (Q.code x).consts else ([], none)) from rfl]
  have hs : ∀ r, (∃ ts : List Text, ts.length = (Q.code x).consts.length ∧ (∀ (k : Nat) y, (Q.code x).consts[k]? = some y → ∃ s, ts[k]? = some s ∧ ConstIs' Q (fun y => disRec Q o n y (d.map (· - 1))) y s) ∧ SeqIs (disassemble Q (x, -1, o) :: ts) r) ↔
      r = Text.seq (disassemble Q (x, -1, o)) (constsGo Q (fun y => disRec Q o n y (d.map (· - 1))) (Q.code x).consts) := by
    intro r
    have : ∀ ts : List Text, (ts.length = (Q.code x).consts.length ∧ (∀ (k : Nat) y, (Q.code x).consts[k]? = some y → ∃ s, ts[k]? = some s ∧ ConstIs' Q (fun y => disRec Q o n y (d.map (· - 1))) y s) ∧ SeqIs (disassemble Q (x, -1, o) :: ts) r) ↔
        ts = (Q.code x).consts.map (constText Q fun y => disRec Q o n y (d.map (· - 1))) ∧ r = seqAll (disassemble Q (x, -1, o) :: ts) := fun ts => by
      rw [← and_assoc, map_iff _ _ (constTextE Q _), seqE _ _]
    simp only [this, exists_eq_left, constsGo_eq]; rfl
  rw [hs]
  cases d with
  | none => simp
  | some d =>
    by_cases h : 0 < d
    · simp [h, show ¬ d ≤ 0 by omega]
    · simp [h, show d ≤ 0 by omega, Text.seq_nil]
/-- The source is compiled under the name `<dis>`, and all of the code is printed. -/
def StrIs (o : Opts) (n : Nat) (i : U × Option Int) (r : Text) : Prop := ∀ c, TryCompileIs Q (i.1, cs "<dis>") c → AfterT c r fun c => r = disRec Q o n c i.2
theorem strE (o : Opts) (n : Nat) : OnlyP (StrIs Q o n) (disStr Q o n) := by
  intro i r; unfold StrIs disStr; simp only [tryCompileE Q _ _, forall_eq, afterT_iff]
/-- The frame of a traceback that is given, even if there are more behind it; without one the last frame of the last exception, for which `sys.last_exc` goes before `sys.last_traceback`; RuntimeError if neither is there. -/
def DistbIs (S : Sys U) (i : Option (Tb U) × Opts) (r : Text) : Prop := (∀ t, i.1 = some t → DisassembleIs Q (t.1.1, t.1.2, i.2) r) ∧ (i.1 = none → ∀ s, (S.lastExc = none → s = S.lastTraceback) → (∀ t, S.lastExc = some t → s = some t) →
  (s = none → r = ([], some ("RuntimeError", "no last traceback to disassemble"))) ∧ (s = some none → r = ([], some ("AttributeError", "'NoneType' object has no attribute 'tb_next'"))) ∧
    ∀ a l, s = some (some (a, l)) → ∀ f, (a :: l).getLast? = some f → DisassembleIs Q (f.1, f.2, i.2) r)
theorem last_eq (a : U × Int) (l : List (U × Int)) : (a :: l).getLast? = some (lastTb (a, l)) := by
  unfold lastTb; rw [List.getLast?_cons]
theorem distbE (S : Sys U) : OnlyP (DistbIs Q S) (distb Q S) := by
  rintro ⟨t, o⟩ r; unfold DistbIs distb; dsimp only
  simp only [disassembleE Q _ _, last_eq, Option.some.injEq, forall_eq']
  cases t with
  | some t => simp
  | none =>
    cases h1 : S.lastExc with
    | some t => cases t with
      | none => simp
      | some t => obtain ⟨⟨a, b⟩, l⟩ := t; simp
    | none => cases h2 : S.lastTraceback with
      | none => simp
      | some t => cases t with
        | none => simp
        | some t => obtain ⟨⟨a, b⟩, l⟩ := t; simp
/-- An attribute of a class or a module: nothing if it is no function, class and so on; a heading, `rec` of it, and an empty line. A TypeError becomes a line, after what was already printed. -/
def AttrText (rec : U → Text) (i : PStr × U) (r : Text) : Prop := (Q.haveCode i.2 = false → r = ([], none)) ∧ (Q.haveCode i.2 = true → ∀ t, (∀ m, (rec i.2).2 = some ("TypeError", m) → t = ((rec i.2).1 ++ [cs ("Sorry: " ++ m)], none)) → ((∀ m, (rec i.2).2 ≠ some ("TypeError", m)) → t = rec i.2) →
  SeqIs [([cs "Disassembly of " ++ i.1 ++ cs ":"], none), t, ([[]], none)] r)
def attrText (rec : U → Text) (i : PStr × U) : Text := if Q.haveCode i.2 then
    let t := rec i.2
    let t := match t.2 with | some e => if e.1 = "TypeError" then (t.1 ++ [cs "Sorry: " ++ cs e.2], none) else t | none => t
    Text.seq ([cs "Disassembly of " ++ i.1 ++ cs ":"], none) (Text.seq t (Text.seq ([[]], none) ([], none))) else ([], none)
theorem attrTextE (rec : U → Text) : OnlyP (AttrText Q rec) (attrText Q rec) := by
  rintro ⟨n, x⟩ r; unfold AttrText attrText; dsimp only
  simp only [seqE _ _]
  cases Q.haveCode x with
  | false => simp
  | true =>
    simp only [reduceCtorEq, false_implies, true_and, true_implies, ite_true]
    rcases rec x with ⟨a, b⟩
    cases b with
    | none => simp [seqAll]
    | some e =>
      obtain ⟨e1, e2⟩ := e
      by_cases h : e1 = "TypeError"
      · subst h; simp [seqAll, cs_app]
      · simp [h, seqAll]
theorem dictGo_eq (rec : U → Text) (l : List (PStr × U)) : dictGo Q rec l = seqAll (l.map (attrText Q rec)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨n, x⟩ := x
    unfold dictGo; rw [List.map_cons]; unfold seqAll attrText
    cases Q.haveCode x with
    | false => show dictGo Q rec l = Text.seq ([], none) _; rw [Text.nil_seq, ih]; rfl
    | true => simp only [ite_true]; rw [ih, Text.seq_assoc, Text.seq_assoc, Text.seq_assoc]; rfl
/-- None: `distb()`. Else what `unwrap` gives is printed: an object with a `__dict__` attribute by attribute, in the order of the names; a code object with all in it; bytes with the arguments alone, without lines and positions; a str as source; for another object it is a TypeError. `rec` prints an attribute, with the same options and depth. -/
def DisIs (S : Sys U) (o : Opts) (n : Nat) (rec : U → Option Int → Text) (i : U × Option Int) (r : Text) : Prop := (Q.isNone i.1 = true → DistbIs Q S (none, o) r) ∧ (Q.isNone i.1 = false → ∀ x, UnwrapIs Q i.1 x → AfterT x r fun x => AfterT (Q.has x "__dict__") r fun b =>
  (b = true → AfterT (Q.dict x) r fun l => ∃ ts : List Text, (ts.length = l.length ∧ ∀ (k : Nat) p, l[k]? = some p → ∃ s, ts[k]? = some s ∧ AttrText Q (fun y => rec y i.2) p s) ∧ SeqIs ts r) ∧
  (b = false → AfterT (Q.has x "co_code") r fun b => (b = true → r = disRec Q o n x i.2) ∧ (b = false →
    (∀ l, Q.isBytes x = some l → ∀ L, LabelsMapIs (l, []) L → AfterT L r fun L => DisBytesIs Q.rep ({ code := l, res := some { labels := L.mapIdx fun k x => (x, (k : Int) + 1) } }, -1, [], some { offW := if o.offsets then (dec (max ((l.length : Int) - 2) 9999)).length else 0, labW := 4 + (dec L.length).length, caches := o.caches }) r) ∧
    (Q.isBytes x = none → (Q.isStr x = true → StrIs Q o n (x, i.2) r) ∧ (Q.isStr x = false → r = ([], some ("TypeError", "don't know how to disassemble " ++ String.ofList ((Q.tyName x).map Char.ofNat) ++ " objects")))))))
theorem afterT_congr {α : Type} (m : R α) (r : Text) (k k' : α → Prop) (h : ∀ a, k a ↔ k' a) : AfterT m r k ↔ AfterT m r k' := and_congr Iff.rfl (forall_congr' fun a => imp_congr_right fun _ => h a)
theorem disE (S : Sys U) (o : Opts) (n : Nat) : OnlyP (DisIs Q S o n (dis Q S o n)) fun i => dis Q S o (n + 1) i.1 i.2 := by
  rintro ⟨x, d⟩ r; unfold DisIs; dsimp only
  conv => rhs; unfold dis
  simp only [distbE Q S _ _, unwrapE Q _ _, labelsMapE _ _, disBytesE _ _ _, strE Q o n _ _, forall_eq]
  cases Q.isNone x with
  | true => simp
  | false =>
    simp only [reduceCtorEq, false_implies, true_and, true_implies, Bool.false_eq_true, ite_false]
    rw [← afterT_iff]
    refine afterT_congr _ _ _ _ fun x => ?_
    rw [← afterT_iff]
    refine afterT_congr _ _ _ _ fun b => ?_
    cases b with
    | true =>
      simp only [reduceCtorEq, false_implies, and_true, true_implies, ite_true]
      rw [← afterT_iff]
      refine afterT_congr _ _ _ _ fun l => ?_
      simp only [map_iff _ _ (attrTextE Q _), seqE _ _, exists_eq_left, dictGo_eq]
    | false =>
      simp only [reduceCtorEq, false_implies, true_and, true_implies, Bool.false_eq_true, ite_false]
      rw [← afterT_iff]
      refine afterT_congr _ _ _ _ fun b => ?_
      cases b with
      | true => simp
      | false =>
        simp only [reduceCtorEq, false_implies, true_and, true_implies, Bool.false_eq_true, ite_false]
        cases Q.isBytes x with
        | some l => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, afterT_iff]; rfl
        | none => cases Q.isStr x <;> simp [noDis]

/-! ### `Bytecode` -/

/-- The code, its lines and its exception table are read here. `first_line` is `co_firstlineno` if it is not given, and nothing is added to the lines then. -/
def InitIs (i : U × Option Int × Option Int × Opts) (r : R (BC U)) : Prop := ∀ x, GetCodeIs Q i.1 x → After x r fun x => ∀ es, TableIs (Q.code x).exctable es → ∃ fl off, (i.2.1 = none → fl = (Q.code x).firstline ∧ off = 0) ∧ (∀ n, i.2.1 = some n → fl = n ∧ off = n - (Q.code x).firstline) ∧
  r = .ok { co := x, firstLine := fl, lineOff := off, starts := startsOf (Q.code x), orig := i.1, cur := i.2.2.1, entries := es, opts := i.2.2.2 }
theorem initE : OnlyP (InitIs Q) (bcInit Q) := by
  rintro ⟨x, f, c, o⟩ r; unfold InitIs bcInit; dsimp only
  simp only [getCodeE Q _ _, tableE _ _, forall_eq]
  rw [← after_iff]
  refine and_congr Iff.rfl (forall_congr' fun y => imp_congr_right fun _ => ?_)
  cases f with
  | none => simp only [true_implies, reduceCtorEq, false_implies, implies_true, true_and]
            exact ⟨by rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩; exact h, fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩
  | some n => simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
              exact ⟨by rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩; exact h, fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩
/-- As `get_instructions`, but with labels for the exception table too. -/
def IterIs (b : BC U) (r : R (Gen (Instr U))) : Prop := ∀ L, LabelsMapIs ((Q.code b.co).code, b.entries) L → After L r fun L => After (codeArray (Q.code b.co, b.opts.adaptive)) r fun a =>
  ∀ q, ResIs (Q.code b.co) L q → ∀ g, GenIs Q.rep (cfg (Q.code b.co) a b.starts b.lineOff q) g → r = .ok g
theorem iterE : OnlyP (IterIs Q) (bcIter Q) := by
  intro b r; unfold IterIs bcIter; simp only [labelsMapE _ _, resE _ _ _, genE _ _ _, forall_eq, after_iff]; rfl
/-- The name of the class, and the repr of the object that was given, in parentheses. -/
def ReprIs (i : PStr × BC U) (r : R PStr) : Prop := After (Q.rep i.2.orig) r fun s => r = .ok (i.1 ++ cs "(" ++ s ++ cs ")")
theorem reprE : OnlyP (ReprIs Q) (bcRepr Q) := by intro i r; unfold ReprIs bcRepr; rw [after_iff]; rfl
/-- The last frame of the traceback, with its `tb_lasti` as the current offset. -/
def FromTbIs (i : Tb U × Bool × Bool) (r : R (BC U)) : Prop := ∀ f, (i.1.1 :: i.1.2).getLast? = some f → InitIs Q (f.1, none, some f.2, { caches := i.2.1, adaptive := i.2.2, offsets := false, positions := false }) r
theorem fromTbE : OnlyP (FromTbIs Q) (bcFromTb Q) := by
  rintro ⟨⟨a, l⟩, c, d⟩ r; unfold FromTbIs bcFromTb; dsimp only; simp only [last_eq, Option.some.injEq, forall_eq', initE Q _ _]
theorem bcInfoE : OnlyP (fun (b : BC U) r => InfoIs Q.rep (Q.code b.co) r) (bcInfo Q) := fun b r => infoE Q.rep (Q.code b.co) r
/-- What was printed as one str, each text with a line feed; or the exception. The marked instruction is that at `current_offset`. -/
def BcDisIs (b : BC U) (r : R PStr) : Prop := After (codeArray (Q.code b.co, b.opts.adaptive)) r fun a => ∀ L, LabelsMapIs ((Q.code b.co).code, b.entries) L → After L r fun L =>
  ∀ q, ResIs (Q.code b.co) L q → ∀ f, FmtIs b.opts (Q.code b.co) b.starts a.length L f → ∀ l, LabeledIs L b.entries l → ∀ t, DisBytesIs Q.rep (cfg (Q.code b.co) a b.starts b.lineOff q, (match b.cur with | some n => n | none => -1), l, some f) t →
    (∀ e, t.2 = some e → r = .error e) ∧ (t.2 = none → r = .ok (t.1.flatMap fun s => s ++ cs "\n"))
theorem value_iff (t : Text) (r : R PStr) : ((∀ e, t.2 = some e → r = .error e) ∧ (t.2 = none → r = .ok (t.1.flatMap fun s => s ++ cs "\n"))) ↔ r = value t := by
  unfold value; cases t.2 with
  | none => simp; rfl
  | some e => obtain ⟨a, b⟩ := e; simp
theorem bcDisE : OnlyP (BcDisIs Q) (bcDis Q) := by
  intro b r; unfold BcDisIs bcDis LabeledIs
  simp only [labelsMapE _ _, resE _ _ _, fmtE _ _ _ _ _ _, disBytesE _ _ _, forall_eq, value_iff, after_iff]
  cases b.cur <;> rfl

/-! ### `main` -/

/-- `ns` is what `parse_args` makes of the arguments; the source is read from the standard input for `-`, also without an argument, and else from the file; it is compiled as `exec` under the name `<stdin>` or that of the file, and `dis` prints it with the four options. -/
def MainIs {V : Type} (E : Argparse.Env V) (S : Sys U) (read : Option PStr → R U) (n : Nat) (args : List PStr) (r : Main) : Prop :=
  (Argparse.parse E mainParser args = .error .help → r = .help) ∧ (∀ m, Argparse.parse E mainParser args = .error (.error m) → r = .usage m) ∧ ∀ ns, Argparse.parse E mainParser args = .ok ns → ∃ t, r = .text t ∧
    ∀ f name, (ns.str "infile" = cs "-" → f = none ∧ name = cs "<stdin>") → (ns.str "infile" ≠ cs "-" → f = some (ns.str "infile") ∧ name = ns.str "infile") → AfterT (read f) t fun s => AfterT (Q.compile s name "exec") t fun c =>
      t = dis Q S { caches := ns.bool "show_caches", adaptive := ns.bool "specialized", offsets := ns.bool "show_offsets", positions := ns.bool "show_positions" } n c none
theorem mainE {V : Type} (E : Argparse.Env V) (S : Sys U) (read : Option PStr → R U) (n : Nat) : OnlyP (MainIs Q E S read n) (main Q E S read n) := by
  intro args r; unfold MainIs main
  cases Argparse.parse E mainParser args with
  | error e => cases e <;> simp
  | ok ns =>
    simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq', afterT_iff]
    by_cases h : ns.str "infile" = cs "-"
    · simp only [h, true_implies, ne_eq, not_true, false_implies, ite_true]
      constructor
      · rintro ⟨t, rfl, h1⟩; rw [h1 _ _ ⟨rfl, rfl⟩]
      · rintro rfl; exact ⟨_, rfl, by rintro _ _ ⟨rfl, rfl⟩; rfl⟩
    · simp only [h, false_implies, true_implies, ne_eq, not_false_eq_true, ite_false]
      constructor
      · rintro ⟨t, rfl, h1⟩; rw [h1 _ _ ⟨rfl, rfl⟩]
      · rintro rfl; exact ⟨_, rfl, by rintro _ _ ⟨rfl, rfl⟩; rfl⟩
end PyLean.CoreLibs.DisMod
