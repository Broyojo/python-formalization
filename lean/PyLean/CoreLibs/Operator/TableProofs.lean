import PyLean.CoreLibs.Operator.Table

/-! Proofs of the tables of Table.lean, and wrong functions that they exclude. -/

namespace PyLean.CoreLibs.Operator.Table

open PyLean PyLean.CoreLibs.Operator

variable {α : Type}

theorem binaryOp1_order (D : Operands α) (s : Nb) (a b : α) (last : Py α) :
    (match binaryOp1 (nbArgs D s) a b with
      | .error e => .error e
      | .ok (.val x) => .ok x
      | .ok .notImplemented => last) =
    firstAnswer ((slotOrder (D.tv.nb s) (D.tw.nb s) D.rel).map (·.run a b)) last := by
  cases hv : D.tv.nb s with
  | none =>
    cases hw : D.tw.nb s with
    | none => simp [binaryOp1, nbArgs, BinArgs.slotw, slotOrder, hv, hw, firstAnswer]
    | some g =>
      cases ht : D.rel.sameType
      · rcases hg : g.run a b with e | (x | _) <;>
          simp [binaryOp1, nbArgs, BinArgs.slotw, slotOrder, hv, hw, ht, hg, firstAnswer]
      · simp [binaryOp1, nbArgs, BinArgs.slotw, slotOrder, hv, hw, ht, firstAnswer]
  | some f =>
    cases hw : D.tw.nb s with
    | none =>
      rcases hf : f.run a b with e | (x | _) <;>
        simp [binaryOp1, nbArgs, BinArgs.slotw, slotOrder, hv, hw, hf, firstAnswer]
    | some g =>
      by_cases hi : g.id = f.id
      · rcases hf : f.run a b with e | (x | _) <;>
          simp [binaryOp1, nbArgs, BinArgs.slotw, slotOrder, hv, hw, hf, hi, firstAnswer]
      · have hi' : ¬ f.id = g.id := fun h => hi h.symm
        cases ht : D.rel.sameType <;> cases hs : D.rel.subtype <;>
          rcases hf : f.run a b with e | (x | _) <;> rcases hg : g.run a b with e' | (y | _) <;>
          simp [binaryOp1, nbArgs, BinArgs.slotw, slotOrder, hv, hw, hf, hg, hi, hi', ht, hs, firstAnswer]

theorem binaryOp1_methods (A B : Cls α) (R : Rel α) (s : Nb) (a b : α) (last : Py α) :
    (match binaryOp1 (nbArgs (classes A B R) s) a b with
      | .error e => .error e
      | .ok (.val x) => .ok x
      | .ok .notImplemented => last) =
    firstAnswer (methodOrder A B R (slotNames s).1 (slotNames s).2 a b) last := by
  rw [binaryOp1_order]
  obtain ⟨ty, sub, idn, ob⟩ := R
  generalize hd : (slotNames s).1 = d
  generalize hr : (slotNames s).2 = r
  cases ty <;> cases sub <;> cases h1 : A.meth d with
  | none => ?_
  | some f1 => ?_
  all_goals
    cases h2 : A.meth r with
    | none => ?_
    | some f2 => ?_
  all_goals
    cases h3 : B.meth r with
    | none => ?_
    | some f3 => ?_
  all_goals
    cases h4 : B.meth d with
    | none => ?_
    | some f4 => ?_
  all_goals
    simp only [classes, heapTy, heapPair, hd, hr, h1, h2, h3, h4, slotOrder, methodOrder, isOverloaded, slotBinary, callMaybe,
      Option.isSome, Bool.or_true, Bool.true_or, Bool.or_false, Bool.or_self, Option.toList, List.map, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false, List.append_nil, List.nil_append, List.cons_append, BEq.rfl, firstAnswer]
  all_goals
    try cases hi : (f2.id != f3.id)
  all_goals try rfl
  all_goals
    try rcases k1 : f1.run a b with e | (x | _)
  all_goals
    try rcases k3 : f3.run b a with e' | (y | _)
  all_goals simp_all [firstAnswer]

theorem binaryOp_order (D : Operands α) (s : Nb) (sym : String) (a b : α) :
    binaryOp (nbArgs D s) sym a b =
    firstAnswer ((slotOrder (D.tv.nb s) (D.tw.nb s) D.rel).map (·.run a b)) (.error (binopError sym D.tv.name D.tw.name)) := by
  rw [← binaryOp1_order]; rfl

theorem isBinary_of (f : Binary) (s : Nb) (sym : String)
    (h : ∀ (α : Type) (D : Operands α) (a b : α), f α D a b = binaryOp (nbArgs D s) sym a b) :
    IsBinary f s sym (slotNames s).1 (slotNames s).2 := by
  refine ⟨fun α D a b => ?_, fun α A B R a b => ?_⟩
  · rw [h, binaryOp_order]; rfl
  · rw [h, ← binaryOp1_methods]; rfl

theorem binaryTable_proven : BinaryTable := by
  intro l hl
  simp only [binaryTable, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    exact isBinary_of _ _ _ (fun _ _ _ _ => rfl)

theorem inplaceOp_order (iop : Option (α → α → Py (Ret α))) (A : BinArgs α) (sym : String) (a b : α)
    (l : List (Py (Ret α)))
    (h : ∀ last : Py α, (match binaryOp1 A a b with
      | .error e => .error e
      | .ok (.val x) => .ok x
      | .ok .notImplemented => last) = firstAnswer l last) :
    inplaceOp iop A sym a b = firstAnswer (iop.toList.map (· a b) ++ l) (.error (binopError sym A.lt A.rt)) := by
  have h' := h (.error (binopError sym A.lt A.rt))
  cases iop with
  | none =>
    refine Eq.trans ?_ h'
    simp only [inplaceOp, binaryIop1]
    rcases binaryOp1 A a b with e | (x | _) <;> rfl
  | some f =>
    rcases hf : f a b with e | (x | _)
    · simp [inplaceOp, binaryIop1, hf, firstAnswer]
    · simp [inplaceOp, binaryIop1, hf, firstAnswer]
    · refine Eq.trans ?_ (Eq.trans h' ?_)
      · simp only [inplaceOp, binaryIop1, hf]
        rcases binaryOp1 A a b with e | (x | _) <;> rfl
      · simp [hf, firstAnswer]

theorem isInplace_of (f : Binary) (s : Nb) (sym : String)
    (h : ∀ (α : Type) (D : Operands α) (a b : α), f α D a b = inplaceOp (D.tv.inb s) (nbArgs D s) sym a b) :
    IsInplace f s sym (inplaceName s) (slotNames s).1 (slotNames s).2 := by
  refine ⟨fun α D a b => ?_, fun α A B R a b => ?_⟩
  · rw [h, inplaceOp_order _ _ _ _ _ _ (fun n => binaryOp1_order D s a b n)]; rfl
  · rw [h, inplaceOp_order _ _ _ _ _ _ (fun n => binaryOp1_methods A B R s a b n)]
    cases hm : A.meth (inplaceName s) <;> simp [classes, heapTy, hm] <;> rfl

theorem bind_pure (x : Py α) : (do let a ← x; return a) = x := by cases x <;> rfl

theorem inplaceTable_proven : InplaceTable := by
  intro l hl
  simp only [inplaceTable, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    first
    | exact isInplace_of _ _ _ (fun _ _ _ _ => rfl)
    | exact isInplace_of _ _ _ (fun _ _ _ _ => bind_pure _)

theorem isUnary_of (f : Unary) (s : Un) (op : UnOp)
    (h : ∀ (α : Type) (D : Operands α) (a : α), f α D a = unaryOp (D.tv.un s) op D.tv.name a) :
    IsUnary f s op.desc (unaryName s) := by
  refine ⟨fun α D a => ⟨fun g hg => ?_, fun hg => ?_⟩, fun α A B R a => ⟨fun g hg => ?_, fun hg => ?_⟩⟩
  · rw [h, hg]; rfl
  · rw [h, hg]; rfl
  · rw [h]; simp only [classes, heapTy, hg]; rfl
  · rw [h]; simp only [classes, heapTy, hg]; rfl

theorem unaryTable_proven : UnaryTable := by
  intro l hl
  simp only [unaryTable, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with h | h | h | h | h | h | h | h | h <;> subst h
  · exact isUnary_of _ _ .abs (fun _ _ _ => rfl)
  · exact isUnary_of _ _ .inv (fun _ _ _ => rfl)
  · exact isUnary_of _ _ .neg (fun _ _ _ => rfl)
  · exact isUnary_of _ _ .pos (fun _ _ _ => rfl)
  · exact isUnary_of _ _ .neg (fun _ _ _ => rfl)
  · exact isUnary_of _ _ .pos (fun _ _ _ => rfl)
  · exact isUnary_of _ _ .abs (fun _ _ _ => rfl)
  · exact isUnary_of _ _ .inv (fun _ _ _ => rfl)
  · exact isUnary_of _ _ .inv (fun _ _ _ => rfl)

def kindOf : RichOp → NoAnswer
  | .eq => .identity
  | .ne => .distinct
  | _ => .unordered

theorem firstAnswer_append_ni (l : List (Py (Ret α))) (d : Py α) :
    firstAnswer (.ok .notImplemented :: l) d = firstAnswer l d := rfl

theorem compare_order (D : Operands α) (op : RichOp) (a b : α) :
    objectRichCompare D a b op =
    firstAnswer (compareOrder D.rel (D.tv.rich.toList.map (· op a b)) (D.tw.rich.toList.map (· op.swapped b a)))
      (noAnswer (kindOf op) op.sym D.rel D.tv.name D.tw.name) := by
  obtain ⟨⟨n1, _, _, _, rv⟩, ⟨n2, _, _, _, rw'⟩, ⟨ty, sub, idn, ob⟩⟩ := D
  cases rv with
  | none =>
    cases rw' with
    | none => cases ty <;> cases sub <;> cases op <;> rfl
    | some g =>
      rcases hg : g op.swapped b a with e | (x | _) <;> cases ty <;> cases sub <;>
        simp [objectRichCompare, richCompare, compareOrder, hg, firstAnswer] <;> cases op <;> rfl
  | some f =>
    cases rw' with
    | none =>
      rcases hf : f op a b with e | (x | _) <;> cases ty <;> cases sub <;>
        simp [objectRichCompare, richCompare, compareOrder, hf, firstAnswer] <;> cases op <;> rfl
    | some g =>
      rcases hf : f op a b with e | (x | _) <;> rcases hg : g op.swapped b a with e' | (y | _) <;> cases ty <;> cases sub <;>
        simp [objectRichCompare, richCompare, compareOrder, hf, hg, firstAnswer] <;> cases op <;> rfl

theorem isCompare_of (f : Binary) (op : RichOp)
    (h : ∀ (α : Type) (D : Operands α) (a b : α), f α D a b = objectRichCompare D a b op) :
    IsCompare f op op.swapped op.sym (nameOp op) (nameOp op.swapped) (kindOf op) := by
  refine ⟨fun α D a b => ?_, fun α A B R a b => ?_⟩
  · rw [h, compare_order]
  · rw [h, compare_order]
    obtain ⟨ty, sub, idn, ob⟩ := R
    cases h1 : A.meth (nameOp op) <;> cases h2 : B.meth (nameOp op.swapped) <;> cases ty <;> cases sub <;>
      simp [classes, heapTy, callMaybe, h1, h2, compareOrder, firstAnswer]
    all_goals
      rename_i g
      rcases hg : g.run _ _ with e | (x | _) <;> simp [firstAnswer]

theorem compareTable_proven : CompareTable := by
  intro l hl
  simp only [compareTable, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact isCompare_of _ .lt (fun _ _ _ _ => rfl)
  · exact isCompare_of _ .le (fun _ _ _ _ => rfl)
  · exact isCompare_of _ .eq (fun _ _ _ _ => rfl)
  · exact isCompare_of _ .ne (fun _ _ _ _ => rfl)
  · exact isCompare_of _ .ge (fun _ _ _ _ => rfl)
  · exact isCompare_of _ .gt (fun _ _ _ _ => rfl)
  · exact isCompare_of _ .eq (fun _ _ _ _ => rfl)
  · exact isCompare_of _ .ne (fun _ _ _ _ => rfl)
  · exact isCompare_of _ .lt (fun _ _ _ _ => rfl)
  · exact isCompare_of _ .le (fun _ _ _ _ => rfl)
  · exact isCompare_of _ .gt (fun _ _ _ _ => rfl)
  · exact isCompare_of _ .ge (fun _ _ _ _ => rfl)

/-! ### Wrong functions

A function meets at most one kind of line: with the line of a neighbour true of it, its own would be false. So `sub` as `a @ b`, `neg` as `+a`,
`lt` as `a <= b` and every other exchange of two functions are excluded at once. -/

/-- A class with one method, which gives 1. -/
def only (d : String) : Cls Nat :=
  ⟨"A", fun n => if n = d then some ⟨1, fun _ _ => .ok (.val 1)⟩ else none, fun n => if n = d then some fun _ => .ok 1 else none⟩

def bare : Cls Nat := ⟨"B", fun _ => none, fun _ => none⟩

def plainRel : Rel Nat := ⟨false, false, false, fun b => if b then 3 else 2⟩

theorem binary_one_line (f : Binary) (s s' : Nb) (sym sym' d d' r r' : String)
    (h : IsBinary f s sym d r) (h' : IsBinary f s' sym' d' r') : d = d' := by
  have h1 := h.2 Nat (only d) bare plainRel 0 0
  have h2 := h'.2 Nat (only d) bare plainRel 0 0
  rw [h1] at h2
  by_cases hd : d' = d
  · exact hd.symm
  · simp [methodOrder, only, bare, plainRel, isOverloaded, firstAnswer, hd] at h2

theorem inplace_one_line (f : Binary) (s s' : Nb) (sym sym' i i' d d' r r' : String) (hne : i ≠ d')
    (h : IsInplace f s sym i d r) (h' : IsInplace f s' sym' i' d' r') : i = i' := by
  have h1 := h.2 Nat (only i) bare plainRel 0 0
  have h2 := h'.2 Nat (only i) bare plainRel 0 0
  rw [h1] at h2
  by_cases hd : i' = i
  · exact hd.symm
  · simp [methodOrder, only, bare, plainRel, isOverloaded, firstAnswer, hd, Ne.symm hne] at h2

theorem unary_one_line (f : Unary) (s s' : Un) (w w' d d' : String)
    (h : IsUnary f s w d) (h' : IsUnary f s' w' d') : d = d' := by
  have h1 := (h.2 Nat (only d) bare plainRel 0).1 (fun _ => .ok 1) (by simp [only])
  by_cases hd : d' = d
  · exact hd.symm
  · have h2 := (h'.2 Nat (only d) bare plainRel 0).2 (by simp [only, hd])
    rw [h1] at h2
    simp at h2

theorem compare_one_line (f : Binary) (o o' p p' : RichOp) (sym sym' d d' r r' : String) (k k' : NoAnswer)
    (h : IsCompare f o p sym d r k) (h' : IsCompare f o' p' sym' d' r' k') : d = d' := by
  have h1 := h.2 Nat (only d) bare plainRel 0 0
  have h2 := h'.2 Nat (only d) bare plainRel 0 0
  rw [h1] at h2
  by_cases hd : d' = d
  · exact hd.symm
  · cases k' <;> simp [compareOrder, noAnswer, only, bare, plainRel, firstAnswer, hd] at h2

/-- `b - a`. -/
def wrongSwapped {α : Type} (D : Operands α) (a b : α) : Py α := pySub ⟨D.tw, D.tv, D.rel⟩ b a

/-- `a.__sub__(b)`, which never asks the right operand. -/
def wrongLeftOnly {α : Type} (D : Operands α) (a b : α) : Py α :=
  match D.tv.nb .subtract with
  | none => .error (binopError "-" D.tv.name D.tw.name)
  | some f =>
    match f.run a b with
    | .error e => .error e
    | .ok (.val x) => .ok x
    | .ok .notImplemented => .error (binopError "-" D.tv.name D.tw.name)

/-- Always `NotImplemented`'s error. -/
def wrongRefuses {α : Type} (D : Operands α) (_ _ : α) : Py α := .error (binopError "-" D.tv.name D.tw.name)

/-- `a -= b` as `a = a - b`: `__isub__` is not looked at. -/
def wrongIsub {α : Type} (D : Operands α) (a b : α) : Py α := pySub D a b

/-- `a -= b; return b`. -/
def wrongIsubReturns {α : Type} (D : Operands α) (a b : α) : Py α := do let _ ← augAssign D .Sub a b; return b

/-- `a.__isub__(b)` with nothing after it. -/
def wrongIsubOnly {α : Type} (D : Operands α) (a b : α) : Py α :=
  match D.tv.inb .subtract with
  | none => .error (binopError "-=" D.tv.name D.tw.name)
  | some f =>
    match f a b with
    | .error e => .error e
    | .ok (.val x) => .ok x
    | .ok .notImplemented => .error (binopError "-=" D.tv.name D.tw.name)

/-- `return a`. -/
def wrongNegSame {α : Type} (_ : Operands α) (a : α) : Py α := .ok a

/-- `-a`, and `a` for a type that has no `__neg__`. -/
def wrongNegQuiet {α : Type} (D : Operands α) (a : α) : Py α :=
  match D.tv.un .negative with
  | none => .ok a
  | some f => f a

/-- `not a >= b`, which gives a `bool` and asks `__ge__`. -/
def wrongLtNotGe {α : Type} (D : Operands α) (a b : α) : Py α :=
  match pyGe D a b with
  | .error e => .error e
  | .ok _ => .ok (D.rel.ofBool false)

/-- `b > a`: the same methods in the other order. -/
def wrongLtSwapped {α : Type} (D : Operands α) (a b : α) : Py α := pyGt ⟨D.tw, D.tv, D.rel⟩ b a

/-- `a is b`. -/
def wrongEqIs {α : Type} (D : Operands α) (_ _ : α) : Py α := .ok (D.rel.ofBool D.rel.identical)

/-- A class whose methods give 1 for the names of `l`. -/
def has (l : List String) (v : Nat) : Cls Nat :=
  ⟨"A", fun n => if n ∈ l then some ⟨v, fun _ _ => .ok (.val v)⟩ else none, fun n => if n ∈ l then some fun _ => .ok v else none⟩

theorem wrong_sub_matmul : ¬IsBinary @pyMatmul .subtract "-" "__sub__" "__rsub__" := fun h =>
  absurd (binary_one_line _ _ _ _ _ _ _ _ _ h (isBinary_of @pyMatmul .matmul "@" fun _ _ _ _ => rfl)) (by decide)

theorem wrong_sub_swapped : ¬IsBinary @wrongSwapped .subtract "-" "__sub__" "__rsub__" := by
  intro h
  exact absurd (h.1 Nat ⟨⟨"A", fun _ => some ⟨1, fun a _ => .ok (.val a)⟩, fun _ => none, fun _ => none, none⟩,
    ⟨"A", fun _ => some ⟨1, fun a _ => .ok (.val a)⟩, fun _ => none, fun _ => none, none⟩, plainRel⟩ 0 1) (by decide)

theorem wrong_sub_left_only : ¬IsBinary @wrongLeftOnly .subtract "-" "__sub__" "__rsub__" := by
  intro h
  exact absurd (h.1 Nat ⟨⟨"A", fun _ => none, fun _ => none, fun _ => none, none⟩,
    ⟨"A", fun _ => some ⟨1, fun a _ => .ok (.val a)⟩, fun _ => none, fun _ => none, none⟩, plainRel⟩ 0 1) (by decide)

theorem wrong_sub_refuses : ¬IsBinary @wrongRefuses .subtract "-" "__sub__" "__rsub__" := by
  intro h
  exact absurd (h.2 Nat (has ["__sub__"] 1) bare plainRel 0 1) (by decide)

theorem wrong_isub_plain : ¬IsInplace @wrongIsub .subtract "-=" "__isub__" "__sub__" "__rsub__" := by
  intro h
  exact absurd (h.2 Nat (has ["__isub__"] 1) bare plainRel 0 1) (by decide)

theorem wrong_isub_returns : ¬IsInplace @wrongIsubReturns .subtract "-=" "__isub__" "__sub__" "__rsub__" := by
  intro h
  exact absurd (h.2 Nat (has ["__isub__"] 1) bare plainRel 0 0) (by decide)

theorem wrong_isub_only : ¬IsInplace @wrongIsubOnly .subtract "-=" "__isub__" "__sub__" "__rsub__" := by
  intro h
  exact absurd (h.2 Nat (has ["__sub__"] 1) bare plainRel 0 0) (by decide)

theorem wrong_neg_pos : ¬IsUnary @pyPos .negative "unary -" "__neg__" := fun h =>
  absurd (unary_one_line _ _ _ _ _ _ _ h (isUnary_of @pyPos .positive .pos fun _ _ _ => rfl)) (by decide)

theorem wrong_neg_same : ¬IsUnary @wrongNegSame .negative "unary -" "__neg__" := by
  intro h
  exact absurd ((h.2 Nat bare bare plainRel 0).2 rfl) (by simp [wrongNegSame])

theorem wrong_neg_quiet : ¬IsUnary @wrongNegQuiet .negative "unary -" "__neg__" := by
  intro h
  exact absurd ((h.2 Nat bare bare plainRel 0).2 rfl) (by simp [wrongNegQuiet, classes, heapTy, bare])

theorem wrong_lt_le : ¬IsCompare @pyLe .lt .gt "<" "__lt__" "__gt__" .unordered := fun h =>
  absurd (compare_one_line _ _ _ _ _ _ _ _ _ _ _ _ _ h (isCompare_of @pyLe .le fun _ _ _ _ => rfl)) (by decide)

theorem wrong_lt_not_ge : ¬IsCompare @wrongLtNotGe .lt .gt "<" "__lt__" "__gt__" .unordered := by
  intro h
  exact absurd (h.2 Nat (has ["__lt__"] 1) bare plainRel 0 1) (by decide)

theorem wrong_lt_swapped : ¬IsCompare @wrongLtSwapped .lt .gt "<" "__lt__" "__gt__" .unordered := by
  intro h
  exact absurd (h.1 Nat ⟨⟨"A", fun _ => none, fun _ => none, fun _ => none, some fun _ _ _ => .ok (.val 1)⟩,
    ⟨"B", fun _ => none, fun _ => none, fun _ => none, some fun _ _ _ => .ok (.val 2)⟩, plainRel⟩ 0 1) (by decide)

/-- `a - b` with the whole type names in its `TypeError`. -/
def wrongSubUncut {α : Type} (D : Operands α) (a b : α) : Py α :=
  match binaryOp1 (nbArgs D .subtract) a b with
  | .error e => .error e
  | .ok (.val x) => .ok x
  | .ok .notImplemented => .error (.typeError s!"unsupported operand type(s) for -: '{D.tv.name}' and '{D.tw.name}'")

/-- `-a` with a name cut at 100 bytes, where the unary operators cut at 200. -/
def wrongNegCut100 {α : Type} (D : Operands α) (a : α) : Py α :=
  match D.tv.un .negative with
  | none => .error (.typeError s!"bad operand type for unary -: '{NameCut.cut100 D.tv.name}'")
  | some f => f a

/-- A cut that counts characters and not bytes. -/
def wrongLtChars {α : Type} (D : Operands α) (a b : α) : Py α :=
  match D.tv.rich, D.tw.rich with
  | none, none => .error (.typeError
      s!"'<' not supported between instances of '{String.ofList (D.tv.name.toList.take 100)}' and '{NameCut.cut100 D.tw.name}'")
  | _, _ => pyLt D a b

def named (n : Nat) (c : Char) : Ty Nat := ⟨String.ofList (List.replicate n c), fun _ => none, fun _ => none, fun _ => none, none⟩

theorem wrong_sub_uncut : ¬IsBinary @wrongSubUncut .subtract "-" "__sub__" "__rsub__" := by
  intro h
  exact absurd (h.1 Nat ⟨named 101 'a', named 1 'a', plainRel⟩ 0 1) (by decide +kernel)

theorem wrong_neg_cut100 : ¬IsUnary @wrongNegCut100 .negative "unary -" "__neg__" := by
  intro h
  exact absurd ((h.1 Nat ⟨named 101 'a', named 1 'a', plainRel⟩ 0).2 rfl) (by decide +kernel)

theorem wrong_lt_chars : ¬IsCompare @wrongLtChars .lt .gt "<" "__lt__" "__gt__" .unordered := by
  intro h
  exact absurd (h.1 Nat ⟨named 51 'é', named 1 'a', plainRel⟩ 0 1) (by decide +kernel)

/-- The cut divides no character: 99 bytes and then `é` give 99 bytes. -/
theorem cut_between : NameCut.cut100 (String.ofList (List.replicate 99 'a' ++ ['é', 'b'])) = String.ofList (List.replicate 99 'a') := by
  decide +kernel

theorem wrong_eq_is : ¬IsCompare @wrongEqIs .eq .eq "==" "__eq__" "__eq__" .identity := by
  intro h
  exact absurd (h.2 Nat (has ["__eq__"] 1) bare plainRel 0 1) (by decide)

theorem wrong_ne_eq : ¬IsCompare @pyEq .ne .ne "!=" "__ne__" "__ne__" .distinct := fun h =>
  absurd (compare_one_line _ _ _ _ _ _ _ _ _ _ _ _ _ h (isCompare_of @pyEq .eq fun _ _ _ _ => rfl)) (by decide)

end PyLean.CoreLibs.Operator.Table
