import PyLean.TextLibs.Pp.Model

/-!
What the bodies of Model.lean do, on every path: an exception of a step is the outcome, with the state that the step left. Each statement holds of
exactly one outcome.
-/

namespace PyLean.TextLibs.Pp

open PyLean PyLean.CoreLibs.Cli

section
variable {U O α β : Type}
abbrev Res (U O α : Type) := Out PyExc (PS U O) α
def Ret (R : Res U O α) (a : α) (s : PS U O) : Prop := R = (.ok a, s)
def Err (R : Res U O α) (e : PyExc) (s : PS U O) : Prop := R = (.error e, s)
/-- `f` is the only function with these outcomes. -/
def Only {A : Type} (Steps : A → PS U O → Res U O α → Prop) (f : A → M U O α) : Prop := ∀ a s R, Steps a s R ↔ R = f a s

theorem then_get (f : PS U O → α) (s : PS U O) (R : Res U O β) (k : α → PS U O → Prop) : Then (get f s) R k ↔ k (f s) s := then_ok _ _ _ _
theorem then_put (f : PS U O → PS U O) (s : PS U O) (R : Res U O β) (k : Unit → PS U O → Prop) : Then (put f s) R k ↔ k () (f s) := then_ok _ _ _ _
theorem then_except (m : M U O α) (p : PyExc → Bool) (h : M U O α) (s : PS U O) (R : Res U O α) :
    R = exceptX m p h s ↔ (∀ a s', m s = (.ok a, s') → R = (.ok a, s')) ∧ ∀ e s', m s = (.error e, s') → if p e = true then R = h s' else R = (.error e, s') := by
  unfold exceptX
  rcases m s with ⟨e | a, s'⟩
  · simp only [Prod.mk.injEq, reduceCtorEq, false_and, false_imp_iff, implies_true, true_and, Except.error.injEq, and_imp]
    refine ⟨fun h1 e' s2 h2 h3 => ?_, fun h1 => ?_⟩
    · subst h2 h3; split <;> simp_all
    · have := h1 e s' rfl rfl; split <;> simp_all
  · simp only [Prod.mk.injEq, Except.ok.injEq, and_imp, reduceCtorEq, false_and, false_imp_iff, implies_true, and_true]
    exact ⟨fun h1 _ _ h2 h3 => by subst h2 h3; exact h1, fun h1 => h1 _ _ rfl rfl⟩

/-! ### `_safe_key`, `_recursion` -/

/-- What `self.obj < other.obj` gives, whatever object it is. If it raises TypeError, or what counts as one: whether the name of the type and the `id` of
the one come before those of the other. The names are taken in this order. -/
def SafeLtSteps (W : World U O) (x : O × O) (s : PS U O) (R : Res U O O) : Prop :=
  (∀ r s', W.lt x.1 x.2 s = (.ok r, s') → Ret R r s') ∧
  ∀ e s', W.lt x.1 x.2 s = (.error e, s') →
    if W.isTypeError e = true then Then (W.typeStr x.1 s') R fun a s => Then (W.typeStr x.2 s) R fun b s => Ret R (W.bool (ltPair a (W.id x.1) b (W.id x.2))) s
    else Err R e s'
def SafeTupleSteps (W : World U O) (t : O) (s : PS U O) (R : Res U O (O × O)) : Prop :=
  Then (W.item t 0 s) R fun a s => Then (W.item t 1 s) R fun b s => Ret R (a, b) s
def RecursionSteps (W : World U O) (o : O) (s : PS U O) (R : Res U O O) : Prop :=
  Then (W.typeName o s) R fun n s => Ret R (W.str (cs "<Recursion on " ++ n ++ cs " with id=" ++ dec (W.id o) ++ cs ">")) s

/-! ### `PrettyPrinter` -/

/-- `a and b` of two objects as a condition: `b` is asked only if `a` is true. -/
def AndThen (W : World U O) (a b : O) (s : PS U O) (R : Res U O β) (k : Bool → PS U O → Prop) : Prop :=
  Then (W.truth a s) R fun x s => if x = true then Then (W.truth b s) R k else k false s

/-- `indent` and `width` as ints, then the four refusals in their order, then the attributes. -/
def InitSteps (W : World U O) (a : Args O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let store (stream : O) (s : PS U O) : Prop :=
    let s := { s with stream := stream }
    Then (W.truth a.compact s) R fun c s => Then (W.truth a.expand { s with compact := c }) R fun e s =>
      Ret R () { s with expand := e, sort := a.sort, underscore := a.underscore }
  Then (W.toInt a.indent s) R fun indent s => Then (W.toInt a.width s) R fun width s =>
    if indent < 0 then Err R (.valueError "indent must be >= 0") s
    else
      let rest (bad : Bool) (s : PS U O) : Prop :=
        if bad = true then Err R (.valueError "depth must be > 0") s
        else if width = 0 then Err R (.valueError "width must be != 0") s
        else AndThen W a.compact a.expand s R fun both s =>
          if both = true then Err R (.valueError "compact and expand are incompatible") s
          else
            let s := { s with depth := a.depth, indentPer := indent, width := width }
            if W.isNone a.stream = true then Then (W.stdout s) R store else store a.stream s
      if W.isNone a.depth = true then rest false s else Then (W.leZero a.depth s) R rest

/-- Nothing for a stream that is None. Else the object is written to the stream by `_format`, and a newline to what is the stream then. -/
def PprintSteps (W : World U O) (S : Meths U O) (o : O) (s : PS U O) (R : Res U O Unit) : Prop :=
  if W.isNone s.stream = true then Ret R () s
  else Then (W.newDict s) R fun d s' => Then (S.format_ o s.stream 0 0 d 0 s') R fun _ s => R = W.write s.stream (W.str [10]) s
def PformatSteps (W : World U O) (S : Meths U O) (o : O) (s : PS U O) (R : Res U O O) : Prop :=
  Then (W.newText s) R fun t s => Then (W.newDict s) R fun d s => Then (S.format_ o t 0 0 d 0 s) R fun _ s => R = W.getvalue t s
def IsrecursiveSteps (W : World U O) (S : Meths U O) (o : O) (s : PS U O) (R : Res U O O) : Prop :=
  Then (W.newDict s) R fun d s => Then (S.format o d (W.int 0) 0 s) R fun r s => Ret R r.2.2 s
/-- `readable` itself if it is false. -/
def IsreadableSteps (W : World U O) (S : Meths U O) (o : O) (s : PS U O) (R : Res U O O) : Prop :=
  Then (W.newDict s) R fun d s => Then (S.format o d (W.int 0) 0 s) R fun r s => Then (W.truth r.2.1 s) R fun x s =>
    if x = true then Then (W.truth r.2.2 s) R fun y s => Ret R (W.bool (!y)) s else Ret R r.2.1 s
def FormatSteps (S : Meths U O) (a : O × O × O × Int) (s : PS U O) (R : Res U O (O × O × O)) : Prop := R = S.safeRepr a.1 a.2.1 a.2.2.1 a.2.2.2 s
/-- `format` gets a copy of the context and `_depth`; what is not readable, and what is recursive, is noted in `self`. -/
def ReprSteps (W : World U O) (S : Meths U O) (a : O × O × Int) (s : PS U O) (R : Res U O O) : Prop :=
  Then (W.copy a.2.1 s) R fun c s => Then (S.format a.1 c s.depth a.2.2 s) R fun r s => Then (W.truth r.2.1 s) R fun x s =>
    Then (W.truth r.2.2 (if x = true then s else { s with readable := false })) R fun y s => Ret R r.1 (if y = true then { s with recursive := true } else s)

/-- An instance, not a class, of a dataclass that prints itself with the `__repr__` that was made for it. Each test only if the ones before it hold. -/
def DataclassThen (W : World U O) (o : O) (s : PS U O) (R : Res U O β) (k : Bool → PS U O → Prop) : Prop :=
  Then (W.isDataclass o s) R fun a s => if a = true then
    Then (W.isType o s) R fun b s => if b = true then k false s else
      Then (W.paramsRepr o s) R fun c s => if c = true then
        Then (W.hasWrapped o s) R fun d s => if d = true then Then (W.isGenerated o s) R k else k false s
      else k false s
  else k false s

/-- What `_format_child` left in `_pending_prefix_len` is taken, and 0 put there. An object that is in the context is written as a recursion, which is
noted. Else its `repr` is written if it fits what is left of the line, or if there is no printer for the object. A printer runs with the `id` of the
object in the context and one level deeper; the `id` stays there if it raises. -/
def Format_Steps (W : World U O) (S : Meths U O) (a : O × O × Int × Int × O × Int) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, st, indent, allowance, ctx, level) := a
  let pre := s.pending
  let within (p : M U O Unit) (s : PS U O) : Prop := Then (W.add ctx (W.id o) s) R fun _ s => Then (p s) R fun _ s => R = W.del ctx (W.id o) s
  Then (W.has ctx (W.id o) { s with pending := 0 }) R fun known s =>
    if known = true then Then (recursion W o s) R fun t s => Then (W.write st t s) R fun _ s => Ret R () { s with recursive := true, readable := false }
    else Then (S.repr o ctx level s) R fun rep s =>
      let room := s.width - indent - pre - allowance
      Then (W.len rep s) R fun n s =>
        if n > room then Then (W.dispatch o s) R fun p s => match p with
          | some p => within (p o st indent allowance ctx (level + 1)) s
          | none => DataclassThen W o s R fun yes s => if yes = true then within (S.dataclass o st indent allowance ctx (level + 1)) s else R = W.write st rep s
        else R = W.write st rep s

/-- `_format_block_start(t, indent)`, `_format_block_end`, `_child_indent`: only `expand` adds a line, and only its absence adds the prefix. -/
def BlockSteps (start : Bool) (a : T × Int) (s : PS U O) (R : Res U O T) : Prop :=
  if s.expand = true then Ret R (if start then a.1 ++ [10] ++ spaces a.2 else [10] ++ spaces a.2 ++ a.1) s else Ret R a.1 s
def ChildIndentSteps (a : Int × Int) (s : PS U O) (R : Res U O Int) : Prop := Ret R (if s.expand = true then a.1 else a.1 + a.2) s
/-- `_format` runs with the length of the prefix in `_pending_prefix_len` if `expand`, and 0 is there afterwards, also after an exception. -/
def FormatChildSteps (S : Meths U O) (a : O × O × Int × Int × O × Int × Int) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, st, indent, allowance, ctx, level, pre) := a
  let r := S.format_ o st indent allowance ctx level (if s.expand = true then { s with pending := pre } else s)
  R = (r.1, { r.2 with pending := 0 })
/-- The indent of a level, in `expand` mode, or one less, since a bracket is there; no call for no spaces. -/
def PaddingSteps (W : World U O) (st : O) (s : PS U O) (R : Res U O Unit) : Prop :=
  let n := if s.expand = true then s.indentPer else s.indentPer - 1
  if n > 0 then R = W.write st (W.str (spaces n)) s else Ret R () s
def UserSteps (W : World U O) (S : Meths U O) (a : O × O × Int × Int × O × Int) (s : PS U O) (R : Res U O Unit) : Prop :=
  let (o, st, indent, allowance, ctx, level) := a
  Then (W.data o s) R fun d s => R = S.format_ d st indent allowance ctx (level - 1) s

/-! ### The functions of the module -/

def PprintFSteps (F : Front U O) (x : O × Args O) (s : PS U O) (R : Res U O Unit) : Prop := Then (F.make x.2 s) R fun p s => R = F.pprint p x.1 s
def PformatFSteps (W : World U O) (F : Front U O) (x : O × Args O) (s : PS U O) (R : Res U O O) : Prop :=
  Then (F.make ⟨x.2.indent, x.2.width, x.2.depth, W.none, x.2.compact, x.2.expand, x.2.sort, x.2.underscore⟩ s) R fun p s => R = F.pformat p x.1 s
def PpSteps (F : Front U O) (x : O × List O × O × List (T × O)) (s : PS U O) (R : Res U O Unit) : Prop :=
  R = F.call (x.1 :: x.2.1) ((cs "sort_dicts", x.2.2.1) :: x.2.2.2) s
/-- `part` of what `PrettyPrinter()._safe_repr(object, {}, None, 0)` gives. -/
def TripleSteps (W : World U O) (F : Front U O) (part : O × O × O → O) (o : O) (s : PS U O) (R : Res U O O) : Prop :=
  Then (F.make ⟨W.int 1, W.int 80, W.none, W.none, W.bool false, W.bool false, W.bool true, W.bool false⟩ s) R fun p s => Then (W.newDict s) R fun d s =>
    Then (F.safeRepr p o d W.none 0 s) R fun r s => Ret R (part r) s
end

/-- Pushes `Then` through a body. -/
macro "steps" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| try simp only [then_bind, then_ite, then_pure, then_get, then_put, then_raise, Ret, Err, $l,*])

section
variable {U O : Type} (W : World U O) (S : Meths U O) (F : Front U O)
set_option allowUnsafeReducibility true in
attribute [local reducible] XM

theorem safeLt_only : Only (SafeLtSteps W) (fun x => safeLt W x.1 x.2) := by
  intro x s R
  unfold safeLt; rw [then_except]
  unfold SafeLtSteps
  refine and_congr Iff.rfl (forall_congr' fun e => forall_congr' fun s' => imp_congr Iff.rfl (ite_iff ?_ Iff.rfl))
  rw [← then_last]; steps []
theorem safeTuple_only : Only (SafeTupleSteps W) (safeTuple W) := by intro x s R; rw [← then_last]; steps [safeTuple, SafeTupleSteps]
theorem recursion_only : Only (RecursionSteps W) (recursion W) := by intro x s R; rw [← then_last]; steps [recursion, RecursionSteps]
theorem init_only : Only (InitSteps W) (initB W) := by
  intro a s R; rw [← then_last]; steps [initB, InitSteps, AndThen]
theorem pprint_only : Only (PprintSteps W S) (pprintB W S) := by
  intro a s R; rw [← then_last]; steps [pprintB, PprintSteps]
  refine ite_iff Iff.rfl (then_congr fun _ _ => then_congr fun _ _ => (then_last _ _).symm)
theorem pformat_only : Only (PformatSteps W S) (pformatB W S) := by
  intro a s R; rw [← then_last]; steps [pformatB, PformatSteps]
  exact then_congr fun _ _ => then_congr fun _ _ => then_congr fun _ _ => (then_last _ _).symm
theorem isrecursive_only : Only (IsrecursiveSteps W S) (isrecursiveB W S) := by intro x s R; rw [← then_last]; steps [isrecursiveB, IsrecursiveSteps]
theorem isreadable_only : Only (IsreadableSteps W S) (isreadableB W S) := by intro x s R; rw [← then_last]; steps [isreadableB, IsreadableSteps]
theorem format_only : Only (FormatSteps S) (fun a => formatB S a.1 a.2.1 a.2.2.1 a.2.2.2) := fun _ _ _ => Iff.rfl
theorem repr_only : Only (ReprSteps W S) (fun a => reprB W S a.1 a.2.1 a.2.2) := by
  intro a s R; rw [← then_last]; steps [reprB, ReprSteps]
  refine then_congr fun c s => then_congr fun r s => then_congr fun x s => ?_
  cases x <;> simp only [if_true, if_false, Bool.true_eq_false, Bool.false_eq_true] <;> refine then_congr fun y s => ?_ <;> cases y <;> simp
theorem dataclass_iff {β : Type} (o : O) (s : PS U O) (R : Res U O β) (k : Bool → PS U O → Prop) : Then (dataclassTest W o s) R k ↔ DataclassThen W o s R k := by
  steps [dataclassTest, DataclassThen]
theorem format__only : Only (Format_Steps W S) (fun a => formatMB W S a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) := by
  rintro ⟨o, st, indent, allowance, ctx, level⟩ s R
  rw [← then_last]; steps [formatMB, Format_Steps]
  refine then_congr fun known s => ite_iff Iff.rfl (then_congr fun rep s => then_congr fun n s => ite_iff (then_congr fun p s => ?_) (then_last _ _).symm)
  cases p with
  | some p => steps []; exact then_congr fun _ _ => then_congr fun _ _ => (then_last _ _).symm
  | none =>
    steps [dataclass_iff]
    have e : ∀ k k' : Bool → PS U O → Prop, (∀ b s, k b s ↔ k' b s) → (DataclassThen W o s R k ↔ DataclassThen W o s R k') := fun k k' h => by
      have : k = k' := by funext b s; exact propext (h b s)
      rw [this]
    exact e _ _ fun b s => ite_iff (then_congr fun _ _ => then_congr fun _ _ => (then_last _ _).symm) (then_last _ _).symm
theorem blockStart_only : Only (BlockSteps true) (fun a => blockStart (U := U) (O := O) a.1 a.2) := by intro x s R; rw [← then_last]; steps [blockStart, BlockSteps, if_true]
theorem blockEnd_only : Only (BlockSteps false) (fun a => blockEnd (U := U) (O := O) a.1 a.2) := by intro x s R; rw [← then_last]; steps [blockEnd, BlockSteps]; exact Iff.rfl
theorem childIndent_only : Only ChildIndentSteps (fun a => childIndent (U := U) (O := O) a.1 a.2) := by
  intro x s R; rw [← then_last]; steps [childIndent, ChildIndentSteps]; split <;> exact Iff.rfl
theorem formatChild_only : Only (FormatChildSteps S) (fun a => formatChild S a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) := by
  rintro ⟨o, st, indent, allowance, ctx, level, pre⟩ s R
  rw [← then_last]; steps [formatChild, FormatChildSteps, then_finally]
  cases s.expand <;> simp only [if_true, if_false, Bool.false_eq_true, then_last]
theorem padding_only : Only (PaddingSteps W) (writePadding W) := by
  intro st s R; rw [← then_last]; steps [writePadding, PaddingSteps]
  cases s.expand <;> simp only [if_true, if_false, Bool.false_eq_true]
  · by_cases h : s.indentPer > 1
    · rw [if_pos h, if_pos (by omega)]; exact (then_last _ _).symm
    · rw [if_neg h, if_neg (by omega)]
  · exact ite_iff (then_last _ _).symm Iff.rfl
theorem user_only : Only (UserSteps W S) (fun a => userB W S a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) := by
  intro a s R; rw [← then_last]; steps [userB, UserSteps]; exact then_congr fun _ _ => (then_last _ _).symm
theorem pprintF_only : Only (PprintFSteps F) (fun x => pprintF F x.1 x.2) := by
  intro a s R; rw [← then_last]; steps [pprintF, PprintFSteps]; exact then_congr fun _ _ => (then_last _ _).symm
theorem pformatF_only : Only (PformatFSteps W F) (fun x => pformatF W F x.1 x.2) := by
  intro a s R; rw [← then_last]; steps [pformatF, PformatFSteps]; exact then_congr fun _ _ => (then_last _ _).symm
theorem pp_only : Only (PpSteps F) (fun x => ppF F x.1 x.2.1 x.2.2.1 x.2.2.2) := fun _ _ _ => Iff.rfl
theorem saferepr_only : Only (TripleSteps W F (·.1)) (safereprF W F) := by intro x s R; rw [← then_last]; steps [safereprF, tripleF, plainArgs, TripleSteps]
theorem isreadableF_only : Only (TripleSteps W F (·.2.1)) (isreadableF W F) := by intro x s R; rw [← then_last]; steps [isreadableF, tripleF, plainArgs, TripleSteps]
theorem isrecursiveF_only : Only (TripleSteps W F (·.2.2)) (isrecursiveF W F) := by intro x s R; rw [← then_last]; steps [isrecursiveF, tripleF, plainArgs, TripleSteps]
end

end PyLean.TextLibs.Pp
