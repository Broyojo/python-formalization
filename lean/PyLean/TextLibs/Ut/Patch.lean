import PyLean.TextLibs.Ut.NcAttr
import PyLean.TextLibs.Ut.Parts

/-! Lib/unittest/mock.py, CPython 3.15.2: _patch (:1335-1682), _get_target, _patch_object, _patch_multiple and patch (:1688-1854), with their laws. What `__enter__` and `__exit__` do is in Ut/PatchEnter.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### What the functions share -/
theorem text_iff {A : T → Prop} {B : Prop} {β : Type} {n : V} {y : β} {a : T → β} {b : V → β} (h : ∀ t, A t ↔ y = a t) (g : B ↔ y = b n) : ((∀ t, n = .str t → A t) ∧ ((∀ t, n ≠ .str t) → B)) ↔ y = (match n with | .str t => a t | n => b n) := by
  cases n with
  | str t => exact ⟨fun l => (h t).1 (l.1 t rfl), fun l => ⟨fun _ q => (by cases q; exact (h _).2 l), fun q => absurd rfl (q t)⟩⟩
  | _ => exact ⟨fun l => g.1 (l.2 fun _ q => by cases q), fun l => ⟨fun _ q => (by cases q), fun _ => g.2 l⟩⟩
/-- `d.update(e)` for the dict d with the names l, and e as a dict with texts as keys; None, a bool and an int cannot be read. -/
def putName (k : T) (v : V) : Names → Names | [] => [(k, v)] | p :: l => if p.1 = k then (k, v) :: l else p :: putName k v l
def updated (l : Names) (e : V) : M Names := match namesOf (inner e) with
  | some m => return m.foldl (fun l p => putName p.1 p.2 l) l
  | none => match e with | .none | .bool _ | .int _ => raise (iterX e) | _ => raise badShape
def Updated {β : Type} (l : Names) (e : V) (s : S) (y : R β) (K : Names → Prop) : Prop := (∀ m, namesOf (inner e) = some m → K (m.foldl (fun l p => putName p.1 p.2 l) l)) ∧
  (namesOf (inner e) = none → ((e = .none ∨ (∃ b, e = .bool b) ∨ ∃ i, e = .int i) → y = (.error (iterX e), s)) ∧ (¬(e = .none ∨ (∃ b, e = .bool b) ∨ ∃ i, e = .int i) → y = (.error badShape, s)))
theorem updated_iff {β : Type} {l e w s} {y : R β} {K} {k : Names → S → R β} (h : ∀ l, K l ↔ y = k l s) : Updated l e s y K ↔ y = Then (updated l e w s) k := by
  unfold Updated updated; rw [opt_iff]
  cases namesOf (inner e) with
  | some m => exact h _
  | none =>
    dsimp only
    cases e with
    | none => exact ⟨fun l => l.1 (.inl rfl), fun l => ⟨fun _ => l, fun n => absurd (.inl rfl) n⟩⟩
    | bool b => exact ⟨fun l => l.1 (.inr (.inl ⟨b, rfl⟩)), fun l => ⟨fun _ => l, fun n => absurd (.inr (.inl ⟨b, rfl⟩)) n⟩⟩
    | int i => exact ⟨fun l => l.1 (.inr (.inr ⟨i, rfl⟩)), fun l => ⟨fun _ => l, fun n => absurd (.inr (.inr ⟨i, rfl⟩)) n⟩⟩
    | _ => exact ⟨fun l => l.2 (by simp), fun l => ⟨fun q => absurd q (by simp), fun _ => l⟩⟩

/-! ### __init__, copy (:1340-1388) -/
structure PatchArgs where
  getter : V
  attr : V
  new : V
  spec : V
  create : V
  specSet : V
  auto : V
  callable : V
  kwargs : V
def notSpecX (attr spec : T) (which it : String) : X := specX (cs "Cannot spec attr " ++ (attr ++ (cs which ++ (spec ++ cs it))))
def paSet (o : V) (a : PatchArgs) : M V := do
  let _ ← setV o "getter" a.getter; let _ ← setV o "attribute" a.attr; let _ ← setV o "new" a.new; let _ ← setV o "new_callable" a.callable; let _ ← setV o "spec" a.spec; let _ ← setV o "create" a.create
  let _ ← setV o "has_local" (.bool false); let _ ← setV o "spec_set" a.specSet; let _ ← setV o "autospec" a.auto; let _ ← setV o "kwargs" a.kwargs
  let _ ← setV o "additional_patchers" (← newM 0 .nil); let _ ← setV o "is_started" (.bool false)
  return .none
def paSpecs (o : V) (a : PatchArgs) : M V := do
  if (← isA "_is_instance_mock" [a.spec]) = true then do let n ← reprM a.attr; let v ← reprM a.spec; raise (notSpecX n v " as the spec has already been mocked out. [spec=" "]")
  else if (← isA "_is_instance_mock" [a.specSet]) = true then do let n ← reprM a.attr; let v ← reprM a.specSet; raise (notSpecX n v " as the spec_set target has already been mocked out. [spec_set=" "]")
  else paSet o a
def paTypos (o : V) (a : PatchArgs) (uns : Option V) : M V := do
  if (← truthM (dflt uns (.bool false))) = false then do let _ ← call "_check_spec_arg_typos" [a.kwargs]; paSpecs o a else paSpecs o a
def paInit (o : V) (a : PatchArgs) (uns : Option V) : M V :=
  if a.callable ≠ .none then
    if a.new ≠ defaultV then raise (valueX (cs "Cannot use 'new' and 'new_callable' together"))
    else if a.auto ≠ .none then raise (valueX (cs "Cannot use 'autospec' and 'new_callable' together")) else paTypos o a uns
  else paTypos o a uns
def PaSet (o : V) (a : PatchArgs) (w : World) (s : S) (y : R V) : Prop :=
  Put o "getter" a.getter w s y fun s => Put o "attribute" a.attr w s y fun s => Put o "new" a.new w s y fun s => Put o "new_callable" a.callable w s y fun s => Put o "spec" a.spec w s y fun s => Put o "create" a.create w s y fun s =>
  Put o "has_local" (.bool false) w s y fun s => Put o "spec_set" a.specSet w s y fun s => Put o "autospec" a.auto w s y fun s => Put o "kwargs" a.kwargs w s y fun s =>
  Put o "additional_patchers" (newV s 0 .nil) w s y fun s => Put o "is_started" (.bool false) w s y fun s => y = (.ok .none, s)
theorem paSet_iff {o a w s y} : PaSet o a w s y ↔ y = paSet o a w s := by
  unfold PaSet paSet; simp only [bind_run, newM_run, then_ok, pure_run]
  exact put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => Iff.rfl
def PaSpecs (o : V) (a : PatchArgs) (w : World) (s : S) (y : R V) : Prop := IsA "_is_instance_mock" [a.spec] w s y fun b s =>
  (b = true → Repr a.attr w s y fun n s => Repr a.spec w s y fun v s => y = (.error (specX (cs "Cannot spec attr " ++ (n ++ (cs " as the spec has already been mocked out. [spec=" ++ (v ++ cs "]"))))), s)) ∧
  (¬b = true → IsA "_is_instance_mock" [a.specSet] w s y fun b s =>
    (b = true → Repr a.attr w s y fun n s => Repr a.specSet w s y fun v s => y = (.error (specX (cs "Cannot spec attr " ++ (n ++ (cs " as the spec_set target has already been mocked out. [spec_set=" ++ (v ++ cs "]"))))), s)) ∧ (¬b = true → PaSet o a w s y))
theorem paSpecs_iff {o a w s y} : PaSpecs o a w s y ↔ y = paSpecs o a w s := by
  unfold PaSpecs paSpecs; simp only [bind_run, ite_run, raise_run]
  exact isA_iff fun _ _ => if_iff (repr_iff fun _ _ => repr_iff fun _ _ => Iff.rfl) (isA_iff fun _ _ => if_iff (repr_iff fun _ _ => repr_iff fun _ _ => Iff.rfl) paSet_iff)
def PaTypos (o : V) (a : PatchArgs) (u : V) (w : World) (s : S) (y : R V) : Prop := Truth u w s y fun b s => (b = false → On (w.ask "_check_spec_arg_typos" [a.kwargs] s) y fun _ s => PaSpecs o a w s y) ∧ (¬b = false → PaSpecs o a w s y)
theorem paTypos_iff {o a u w s y} : PaTypos o a (dflt u (.bool false)) w s y ↔ y = paTypos o a u w s := by
  unfold PaTypos paTypos; simp only [bind_run, ite_run]; exact truth_iff fun _ _ => if_iff (on_iff fun _ _ => paSpecs_iff) paSpecs_iff
def PaInitAt (o : V) (a : PatchArgs) (uns : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ u, Arg uns (.bool false) u →
  (a.callable ≠ .none → (a.new ≠ .meth (cs "DEFAULT") → y = (.error (builtinX "ValueError" [] (cs "Cannot use 'new' and 'new_callable' together")), s)) ∧
    (¬a.new ≠ .meth (cs "DEFAULT") → (a.auto ≠ .none → y = (.error (builtinX "ValueError" [] (cs "Cannot use 'autospec' and 'new_callable' together")), s)) ∧ (¬a.auto ≠ .none → PaTypos o a u w s y))) ∧ (¬a.callable ≠ .none → PaTypos o a u w s y)
theorem paInit_iff {o a u w s y} : PaInitAt o a u w s y ↔ y = paInit o a u w s := by
  unfold PaInitAt paInit; rw [one_iff fun _ => arg_iff]; simp only [ite_run]
  exact if_iff (if_iff Iff.rfl (if_iff Iff.rfl paTypos_iff)) paTypos_iff
/-- `[p.copy() for p in l]` -/
def copies : List V → M (List V) | [] => return [] | p :: l => do let c ← meth p "copy"; return c :: (← copies l)
def Copies {β : Type} (w : World) (y : R β) (K : List V → S → Prop) : List V → List V → S → Prop | [], r, s => K r s | p :: l, r, s => Meth p "copy" [] w s y fun c s => Copies w y K l (r ++ [c]) s
theorem copies_iff {β : Type} {w} {y : R β} {K} {k : List V → S → R β} : ∀ {l r s}, (∀ v s, K v s ↔ y = k v s) → (Copies w y K l r s ↔ y = Then (copies l w s) fun v s => k (r ++ v) s)
  | [], r, s, h => by unfold Copies copies; rw [pure_run, then_ok, List.append_nil]; exact h _ _
  | p :: l, r, s, h => by
    unfold Copies copies; simp only [bind_run, then_then, pure_run, then_ok]
    refine meth_iff fun c s => (copies_iff h).trans ?_
    simp only [List.append_assoc, List.singleton_append]
def paCopy (o : V) : M V := do
  let g ← readP o "getter"; let a ← readP o "attribute"; let n ← readP o "new"; let sp ← readP o "spec"; let c ← readP o "create"; let ss ← readP o "spec_set"; let au ← readP o "autospec"; let nc ← readP o "new_callable"; let k ← readP o "kwargs"
  let p ← call "_patch" [g, a, n, sp, c, ss, au, nc, k]
  let _ ← setV p "attribute_name" (← readP o "attribute_name")
  let l ← copies (← iterM (← readP o "additional_patchers"))
  let _ ← setV p "additional_patchers" (← newM 0 (V.list l))
  return p
def PaCopyAt (o : V) (w : World) (s : S) (y : R V) : Prop :=
  ReadP o "getter" w s y fun g s => ReadP o "attribute" w s y fun a s => ReadP o "new" w s y fun n s => ReadP o "spec" w s y fun sp s => ReadP o "create" w s y fun c s => ReadP o "spec_set" w s y fun ss s => ReadP o "autospec" w s y fun au s =>
  ReadP o "new_callable" w s y fun nc s => ReadP o "kwargs" w s y fun k s => On (w.ask "_patch" [g, a, n, sp, c, ss, au, nc, k] s) y fun p s => ReadP o "attribute_name" w s y fun an s => Put p "attribute_name" an w s y fun s =>
  ReadP o "additional_patchers" w s y fun l s => Iter l w s y fun l s => Copies w y (fun l s => Put p "additional_patchers" (newV s 0 (V.list l)) w s y fun s => y = (.ok p, s)) l [] s
theorem paCopy_iff {o w s y} : PaCopyAt o w s y ↔ y = paCopy o w s := by
  unfold PaCopyAt paCopy; simp only [bind_run, then_then, newM_run, then_ok, pure_run]
  refine readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun p _ => readP_iff fun _ _ => put_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ => ?_
  exact copies_iff (r := []) (k := fun l s => Then (setV p "additional_patchers" (newV s 0 (V.list l)) w s) fun _ s => (.ok p, s)) fun _ _ => put_iff fun _ _ => Iff.rfl

/-! ### The decorators (:1391-1459): `__call__` is pdCall. -/
/-- `for attr in dir(klass)`; p is the function patch, whose TEST_PREFIX is asked for each name. -/
def paClassStep (d : Kinds) (o klass p : V) (n : T) : M Unit := do
  if (← prefixM d n (← readP p "TEST_PREFIX")) = true then do
    let v ← readN klass n
    if (← hasM v "__call__") = true then do let c ← meth o "copy"; let r ← callV c [v]; let _ ← call "setattr" [klass, .str n, r]; return () else return ()
  else return ()
def PaClassStep {β : Type} (d : Kinds) (o klass p : V) (w : World) (y : R β) (n : T) (s : S) (K : S → Prop) : Prop := ReadP p "TEST_PREFIX" w s y fun q s => PrefixAt d n q s y fun b s =>
  (b = true → ReadN klass n w s y fun v s => Has v "__call__" w s y fun b s => (b = true → Meth o "copy" [] w s y fun c s => Called c [v] [] w s y fun r s => On (w.ask "setattr" [klass, .str n, r] s) y fun _ s => K s) ∧ (¬b = true → K s)) ∧ (¬b = true → K s)
theorem paClassStep_iff {β : Type} {d o c p w} {y : R β} {n s K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : PaClassStep d o c p w y n s K ↔ y = Then (paClassStep d o c p n w s) k := by
  unfold PaClassStep paClassStep; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact readP_iff fun _ _ => prefixAt_iff fun _ _ => if_iff (readN_iff fun _ _ => has_iff fun _ _ => if_iff (meth_iff fun _ _ => called_iff fun _ _ => on_iff fun _ _ => h _) (h _)) (h _)
def paClassAll (d : Kinds) (o klass p : V) : List T → M Unit | [] => return () | n :: l => do paClassStep d o klass p n; paClassAll d o klass p l
def PaClassAll {β : Type} (d : Kinds) (o klass p : V) (w : World) (y : R β) (K : S → Prop) : List T → S → Prop | [], s => K s | n :: l, s => PaClassStep d o klass p w y n s (PaClassAll d o klass p w y K l)
theorem paClassAll_iff {β : Type} {d o c p w} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : ∀ {l s}, PaClassAll d o c p w y K l s ↔ y = Then (paClassAll d o c p l w s) k
  | [], _ => h _
  | n :: l, _ => by unfold PaClassAll paClassAll; rw [bind_run, then_then]; exact paClassStep_iff fun _ => paClassAll_iff h
def paClass (d : Kinds) (o klass p : V) : M V := do paClassAll d o klass p (← namesT (← iterM (← call "dir" [klass]))); return klass
def PaClassAt (c : Kinds) (o klass p : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "dir" [klass] s) y fun d s => Iter d w s y fun l s => NamesT l s y fun l => PaClassAll c o klass p w y (fun s => y = (.ok klass, s)) l s
theorem paClass_iff {d o c p w s y} : PaClassAt d o c p w s y ↔ y = paClass d o c p w s := by
  unfold PaClassAt paClass; simp only [bind_run, pure_run]; exact on_iff fun _ _ => iter_iff fun _ _ => namesT_iff fun _ => paClassAll_iff (k := fun _ s => (.ok c, s)) fun _ => Iff.rfl
/-- The function `patched` is known by its place, and by the self and the func that it holds. -/
def paDecorate (name : String) (o f : V) : M V := do
  if (← hasM f "patchings") = true then do let _ ← meth (← readP f "patchings") "append" [o]; return f
  else do
    let p ← callV (← call "wraps" [f]) [V.list [cls name, o, f]]
    let _ ← setV p "patchings" (← newM 0 (V.list [o]))
    return p
def PaDecorateAt (name : String) (o f : V) (w : World) (s : S) (y : R V) : Prop := Has f "patchings" w s y fun b s => (b = true → ReadP f "patchings" w s y fun l s => Meth l "append" [o] w s y fun _ s => y = (.ok f, s)) ∧
  (¬b = true → On (w.ask "wraps" [f] s) y fun d s => Called d [.cons (.meth (cs name)) (.cons o (.cons f .nil))] [] w s y fun p s => Put p "patchings" (newV s 0 (.cons o .nil)) w s y fun s => y = (.ok p, s))
theorem paDecorate_iff {n o f w s y} : PaDecorateAt n o f w s y ↔ y = paDecorate n o f w s := by
  unfold PaDecorateAt paDecorate; simp only [bind_run, ite_run, then_then, newM_run, then_ok, pure_run]
  exact has_iff fun _ _ => if_iff (readP_iff fun _ _ => meth_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => called_iff fun _ _ => put_iff fun _ _ => Iff.rfl)

/-! ### decoration_helper, and what a decorated function does (:1414-1453) -/
/-- `for patching in patched.patchings`: ex are the arguments to add, kw the keyword arguments. -/
def enterAll (stack : V) : List V → List V → Names → M (List V × Names)
  | [], ex, kw => return (ex, kw)
  | p :: l, ex, kw => do
    let a ← meth stack "enter_context" [p]
    if (← readP p "attribute_name") ≠ .none then do enterAll stack l ex (← updated kw a)
    else if (← readP p "new") = defaultV then enterAll stack l (ex ++ [a]) kw else enterAll stack l ex kw
def EnterAll {β : Type} (stack : V) (w : World) (y : R β) (K : List V → Names → S → Prop) : List V → List V → Names → S → Prop
  | [], ex, kw, s => K ex kw s
  | p :: l, ex, kw, s => Meth stack "enter_context" [p] w s y fun a s => ReadP p "attribute_name" w s y fun n s => (n ≠ .none → Updated kw a s y fun kw => EnterAll stack w y K l ex kw s) ∧
    (¬n ≠ .none → ReadP p "new" w s y fun n s => (n = .meth (cs "DEFAULT") → EnterAll stack w y K l (ex ++ [a]) kw s) ∧ (¬n = .meth (cs "DEFAULT") → EnterAll stack w y K l ex kw s))
theorem enterAll_iff {β : Type} {c w} {y : R β} {K} {k : List V × Names → S → R β} (h : ∀ a b s, K a b s ↔ y = k (a, b) s) : ∀ {l ex kw s}, EnterAll c w y K l ex kw s ↔ y = Then (enterAll c l ex kw w s) k
  | [], _, _, _ => h _ _ _
  | p :: l, _, _, _ => by
    unfold EnterAll enterAll; simp only [bind_run, ite_run, then_then, then_ite]
    exact meth_iff fun _ _ => readP_iff fun _ _ => if_iff (updated_iff fun _ => enterAll_iff h) (readP_iff fun _ _ => if_iff (enterAll_iff h) (enterAll_iff h))
/-- The block of the with statement of the generator up to its yield: st is what `__enter__` gave. -/
def helperIn (st patched : V) (args : List V) (kw : Names) : M (List V × Names) := do
  let r ← enterAll st (← iterM (← readP patched "patchings")) [] kw
  return (args ++ r.1, r.2)
def HelperIn (st patched : V) (args : List V) (kw : Names) (w : World) (s : S) (z : R (List V × Names)) : Prop := ReadP patched "patchings" w s z fun l s => Iter l w s z fun l s =>
  EnterAll st w z (fun ex kw s => z = (.ok (args ++ ex, kw), s)) l [] kw s
theorem helperIn_iff {c p a k w s z} : HelperIn c p a k w s z ↔ z = helperIn c p a k w s := by
  unfold HelperIn helperIn; simp only [bind_run, pure_run]; exact readP_iff fun _ _ => iter_iff fun _ _ => enterAll_iff (k := fun r s => (.ok (a ++ r.1, r.2), s)) fun _ _ _ => Iff.rfl
/-- Is e, of which the ExitStack c is told in the generator, let pass? -/
def told (c : V) (e : X) : M Bool := noStopM (isA "__exit__" (c :: excArgs e))
def Told {β : Type} (c : V) (e : X) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ∀ r : R Bool, IsA "__exit__" [c, .meth (e.mro.headD []), excObj e, .meth (cs "traceback")] w s r (fun b s => r = (.ok b, s)) → ∀ z, NoStop r z → On z y K
theorem told_iff {β : Type} {c e w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : Told c e w s y K ↔ y = Then (told c e w s) k := by
  unfold Told told noStopM
  rw [one_iff (c := isA "__exit__" (c :: excArgs e) w s) fun r => (isA_iff (k := fun b s => (.ok b, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure]; exact Iff.rfl), one_iff fun _ => noStop_iff]
  exact on_iff h
/-- Behind an exception e of the body: back says of the state behind the call of `__exit__` whether the exception x that this call raised is the object e itself, or a RuntimeError with this object as its `__cause__`. Then contextlib lets the with statement raise e (Lib/contextlib.py:207-260), when e is a StopIteration; else a StopIteration x of the generator is a RuntimeError. -/
def GoesBack (back : S → Bool) (e x : X) (s : S) : Prop := e.is "StopIteration" = true ∧ (x.is "StopIteration" = true ∨ x.is "RuntimeError" = true) ∧ back s = true
instance {b e x s} : Decidable (GoesBack b e x s) := inferInstanceAs (Decidable (_ ∧ _))
def toldBody (back : S → Bool) (c : V) (e : X) : M V := fun w s => match isA "__exit__" (c :: excArgs e) w s with
  | (.ok b, s) => if b = true then (.ok .none, s) else (.error e, s)
  | (.error x, s) => if GoesBack back e x s then (.error e, s) else noStop (.error x, s)
def ToldBody (back : S → Bool) (c : V) (e : X) (w : World) (s : S) (y : R V) : Prop := ∀ r : R Bool, IsA "__exit__" [c, .meth (e.mro.headD []), excObj e, .meth (cs "traceback")] w s r (fun b s => r = (.ok b, s)) →
  (∀ x s, r = (.error x, s) → (GoesBack back e x s → y = (.error e, s)) ∧ (¬GoesBack back e x s → NoStop (.error x, s) y)) ∧ ∀ b s, r = (.ok b, s) → (b = true → y = (.ok .none, s)) ∧ (¬b = true → y = (.error e, s))
def noYieldX : X := builtinX "RuntimeError" [] (cs "generator didn't yield")
/-- `with self.decoration_helper(patched, args, keywargs) as (a, k): return body(a, k)`: a StopIteration of the generator itself comes out as a RuntimeError, one of body as it is. -/
def helperRun (back : S → Bool) (patched : V) (args : List V) (kw : Names) (body : List V → Names → M V) : M V := do
  let c ← noStopM (call "contextlib.ExitStack")
  let st ← noStopM (call "__enter__" [c])
  fun w s => match helperIn st patched args kw w s with
    | (.error e, s) => (do if (← told c e) = true then raise noYieldX else noStopM (raise e) : M V) w s
    | (.ok a, s) => match body a.1 a.2 w s with
      | (.error e, s) => toldBody back c e w s
      | (.ok v, s) => (do let _ ← noStopM (call "__exit__" [c, .none, .none, .none]); return v : M V) w s
/-- Body says what the block of the with statement gives for its two values. -/
def HelperAt (back : S → Bool) (patched : V) (args : List V) (kw : Names) (Body : List V → Names → World → S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := ∀ c, NoStop (w.ask "contextlib.ExitStack" [] s) c → On c y fun c s => ∀ st, NoStop (w.ask "__enter__" [c] s) st → On st y fun st s => ∀ z, HelperIn st patched args kw w s z →
  (∀ e s, z = (.error e, s) → Told c e w s y fun b s => (b = true → y = (.error (builtinX "RuntimeError" [] (cs "generator didn't yield")), s)) ∧ (¬b = true → NoStop (.error e, s) y)) ∧
  (∀ a k s, z = (.ok (a, k), s) → ∀ r, Body a k w s r →
    (∀ e s, r = (.error e, s) → ToldBody back c e w s y) ∧
    (∀ v s, r = (.ok v, s) → ∀ x, NoStop (w.ask "__exit__" [c, .none, .none, .none] s) x → On x y fun _ s => y = (.ok v, s)))
theorem ends_error {α : Type} {e s} {A : X → S → Prop} {B : α → S → Prop} : ((∀ e' s', ((.error e, s) : R α) = (.error e', s') → A e' s') ∧ ∀ v s', ((.error e, s) : R α) = (.ok v, s') → B v s') ↔ A e s :=
  ⟨fun l => l.1 _ _ rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩
theorem ends_ok {α : Type} {v s} {A : X → S → Prop} {B : α → S → Prop} : ((∀ e s', ((.ok v, s) : R α) = (.error e, s') → A e s') ∧ ∀ v' s', ((.ok v, s) : R α) = (.ok v', s') → B v' s') ↔ B v s :=
  ⟨fun l => l.2 _ _ rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact l⟩⟩
theorem toldBody_iff {q c e w s y} : ToldBody q c e w s y ↔ y = toldBody q c e w s := by
  unfold ToldBody toldBody
  rw [one_iff (c := isA "__exit__" (c :: excArgs e) w s) fun r => (isA_iff (k := fun b s => (.ok b, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure]; exact Iff.rfl)]
  rcases isA "__exit__" (c :: excArgs e) w s with ⟨x | b, s⟩
  · rw [ends_error]; exact if_iff Iff.rfl noStop_iff
  · rw [ends_ok]; exact if_iff Iff.rfl Iff.rfl
theorem helper_iff {q p a k Body body w s y} (h : ∀ a k w s r, Body a k w s r ↔ r = body a k w s) : HelperAt q p a k Body w s y ↔ y = helperRun q p a k body w s := by
  unfold HelperAt helperRun; rw [one_iff fun _ => noStop_iff, bind_run]
  refine on_iff fun c s => ?_
  rw [one_iff fun _ => noStop_iff, bind_run]
  refine on_iff fun st s => ?_
  rw [one_iff fun _ => helperIn_iff]
  have pair : ∀ {P : List V → Names → S → Prop} {z : R (List V × Names)}, (∀ a k s, z = (.ok (a, k), s) → P a k s) ↔ ∀ v s, z = (.ok v, s) → P v.1 v.2 s := ⟨fun l v s q => l v.1 v.2 s q, fun l a k s q => l (a, k) s q⟩
  rw [pair]
  rcases helperIn st p a k w s with ⟨e | v, s⟩
  · rw [ends_error]; simp only [bind_run, ite_run]; exact told_iff fun _ _ => if_iff Iff.rfl noStop_iff
  · rw [ends_ok, one_iff fun r => h v.1 v.2 w s r]
    dsimp only
    rcases body v.1 v.2 w s with ⟨e | v, s⟩
    · rw [ends_error]; exact toldBody_iff
    · rw [ends_ok, one_iff fun _ => noStop_iff]; dsimp only; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
/-- A call of the function that decorate_callable makes -/
def paInner (back : S → Bool) (patched f : V) (args : List V) (kw : Names) : M V := helperRun back patched args kw fun a k => callV f a k
def PaInnerAt (back : S → Bool) (patched f : V) (args : List V) (kw : Names) : World → S → R V → Prop := HelperAt back patched args kw fun a k w s r => Called f a k w s r fun v s => r = (.ok v, s)
theorem paInner_iff {q p f a k w s y} : PaInnerAt q p f a k w s y ↔ y = paInner q p f a k w s := helper_iff fun _ _ _ _ _ => called_end
/-- What awaiting a call of the function of decorate_async_callable gives -/
def paInnerA (back : S → Bool) (patched f : V) (args : List V) (kw : Names) : M V := fun w s => coroStop (helperRun back patched args kw (fun a k => do awaitM (← callV f a k)) w s)
def PaInnerAAt (back : S → Bool) (patched f : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := ∀ z, HelperAt back patched args kw (fun a k w s r => Called f a k w s r fun v s => Awaited v w s r fun v s => r = (.ok v, s)) w s z → CoroStop z y
theorem paInnerA_iff {q p f a k w s y} : PaInnerAAt q p f a k w s y ↔ y = paInnerA q p f a k w s := by
  refine (one_iff fun z => helper_iff fun _ _ _ _ _ => ?_).trans coroStop_iff
  rw [bind_run]; exact called_iff fun _ _ => awaited_last

/-! ### _get_target, _patch_object, _patch_multiple, patch (:1688-1854) -/
/-- The text before the last dot, and the one behind it -/
def lastDot : T → Option (T × T) | [] => none | c :: l => match lastDot l with | some (a, b) => some (c :: a, b) | none => if c = 46 then some ([], l) else none
theorem lastDot_none : ∀ {t}, lastDot t = none ↔ 46 ∉ t
  | [] => by simp [lastDot]
  | c :: l => by
    have ih := lastDot_none (t := l)
    unfold lastDot
    cases h : lastDot l with
    | some p => rw [h] at ih; simp only [reduceCtorEq, false_iff, Decidable.not_not] at ih; simp [ih]
    | none => rw [h] at ih; have := ih.1 rfl; by_cases q : c = 46 <;> simp [q, this, eq_comm]
theorem lastDot_some : ∀ {t a b}, lastDot t = some (a, b) ↔ t = a ++ 46 :: b ∧ 46 ∉ b
  | [], a, b => by cases a <;> simp [lastDot]
  | c :: l, a, b => by
    unfold lastDot
    cases h : lastDot l with
    | some p =>
      obtain ⟨x, z⟩ := p
      have q := lastDot_some.1 h
      cases a with
      | nil => simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, List.nil_append, List.cons.injEq, false_iff, not_and]; rintro ⟨_, rfl⟩; rw [q.1]; simp
      | cons d a =>
        have ih := lastDot_some (t := l) (a := a) (b := b)
        rw [h] at ih; simp only [Option.some.injEq, Prod.mk.injEq] at ih
        simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, List.cons_append, and_assoc, ih]
    | none =>
      have q := lastDot_none.1 h
      cases a with
      | nil => by_cases e : c = 46 <;> simp [e]; · rintro rfl; exact q
      | cons d a =>
        have : ¬(l = a ++ 46 :: b) := fun e => q (by rw [e]; simp)
        by_cases e : c = 46 <;> simp [e, this]
def targetX (r : T) : X := typeX (cs "Need a valid target to patch. You supplied: " ++ r)
def targetEnd (a b : V) : M V := do return V.list [← call "partial" [cls "pkgutil.resolve_name", a], b]
def badTarget (t : V) : M V := do raise (targetX (← reprM t))
def getTarget (t : V) : M V := match t with
  | .str u => match lastDot u with | some (a, b) => targetEnd (.str a) (.str b) | none => badTarget t
  | t => fun w s => Else ((do unpackTwo (← meth t "rsplit" [st ".", .int 1]) : M (V × V)) w s) ["TypeError", "ValueError", "AttributeError"] (fun _ s => badTarget t w s) fun r s => targetEnd r.1 r.2 w s
def TargetEnd (a b : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "partial" [.meth (cs "pkgutil.resolve_name"), a] s) y fun p s => y = (.ok (V.list [p, b]), s)
def BadTarget (t : V) (w : World) (s : S) (y : R V) : Prop := Repr t w s y fun r s => y = (.error (builtinX "TypeError" [] (cs "Need a valid target to patch. You supplied: " ++ r)), s)
def GetTargetAt (t : V) (w : World) (s : S) (y : R V) : Prop :=
  (∀ u, t = .str u → (∀ a b, u = a ++ 46 :: b → 46 ∉ b → TargetEnd (.str a) (.str b) w s y) ∧ (46 ∉ u → BadTarget t w s y)) ∧
  ((∀ u, t ≠ .str u) → ∀ r : R (V × V), Meth t "rsplit" [.str (cs "."), .int 1] w s r (fun v s => UnpackTwo v w s r fun a b s => r = (.ok (a, b), s)) → Or r ["TypeError", "ValueError", "AttributeError"] y (fun _ s => BadTarget t w s y) fun r s => TargetEnd r.1 r.2 w s y)
theorem getTarget_iff {t w s y} : GetTargetAt t w s y ↔ y = getTarget t w s := by
  have bad : ∀ {t s}, BadTarget t w s y ↔ y = badTarget t w s := by intro t s; unfold BadTarget badTarget; simp only [bind_run, raise_run]; exact repr_iff fun _ _ => Iff.rfl
  have fin : ∀ {a b s}, TargetEnd a b w s y ↔ y = targetEnd a b w s := by intro a b s; unfold TargetEnd targetEnd; simp only [bind_run, pure_run, cls]; exact on_iff fun _ _ => Iff.rfl
  unfold GetTargetAt getTarget
  split
  · next u =>
    refine Iff.trans ⟨fun l => l.1 u rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => absurd rfl (q u)⟩⟩ ?_
    cases h : lastDot u with
    | none => exact ⟨fun l => bad.1 (l.2 (lastDot_none.1 h)), fun l => ⟨fun a b e _ => absurd (by rw [e]; simp) (lastDot_none.1 h), fun _ => bad.2 l⟩⟩
    | some p =>
      obtain ⟨a, b⟩ := p
      have q := lastDot_some.1 h
      refine ⟨fun l => fin.1 (l.1 a b q.1 q.2), fun l => ⟨fun a' b' e n => ?_, fun n => absurd (by rw [q.1]; simp) n⟩⟩
      have := lastDot_some.2 ⟨e, n⟩; rw [h] at this; cases this; exact fin.2 l
  · next n =>
    refine Iff.trans ⟨fun l => l.2 fun u q => n u q, fun l => ⟨fun u q => absurd q (n u), fun _ => l⟩⟩ ?_
    have two : ∀ r : R (V × V), (Meth t "rsplit" [.str (cs "."), .int 1] w s r fun v s => UnpackTwo v w s r fun a b s => r = (.ok (a, b), s)) ↔ r = (do unpackTwo (← meth t "rsplit" [st ".", .int 1]) : M (V × V)) w s := fun r => by
      rw [bind_run]; exact meth_iff fun v s => (unpackTwo_iff (k := fun p s => (.ok p, s)) fun _ _ _ => Iff.rfl).trans (by rw [then_pure])
    rw [one_iff two]; exact or_iff (fun _ _ => bad) fun _ _ => fin
structure PatchOpts where
  new : Option V := none
  spec : Option V := none
  create : Option V := none
  specSet : Option V := none
  auto : Option V := none
  callable : Option V := none
  unsafe_ : Option V := none
  kw : Names := []
/-- `_patch(getter, attribute, new, spec, create, spec_set, autospec, new_callable, kwargs, unsafe=unsafe)` -/
def patchWith (g a : V) (o : PatchOpts) : M V :=
  call "_patch" [g, a, dflt o.new defaultV, dflt o.spec .none, dflt o.create (.bool false), dflt o.specSet .none, dflt o.auto .none, dflt o.callable .none, dictV o.kw] [(cs "unsafe", dflt o.unsafe_ (.bool false))]
def PatchWith (g a : V) (o : PatchOpts) (w : World) (s : S) (y : R V) : Prop := ∀ new, Arg o.new (.meth (cs "DEFAULT")) new → ∀ spec, Arg o.spec .none spec → ∀ create, Arg o.create (.bool false) create → ∀ specSet, Arg o.specSet .none specSet → ∀ auto, Arg o.auto .none auto →
  ∀ callable, Arg o.callable .none callable → ∀ uns, Arg o.unsafe_ (.bool false) uns → y = w.ask "_patch" [g, a, new, spec, create, specSet, auto, callable, dictV o.kw] s [(cs "unsafe", uns)]
theorem patchWith_iff {g a o w s y} : PatchWith g a o w s y ↔ y = patchWith g a o w s := by
  unfold PatchWith patchWith; repeat rw [one_iff fun _ => arg_iff]
  exact Iff.rfl
/-- The getter is `lambda: target`, known by its place and by the target. -/
def patchObject (t a : V) (o : PatchOpts) : M V := match t with
  | .str _ => do raise (typeX ((← reprM t) ++ cs " must be the actual object to be patched, not a str"))
  | t => patchWith (V.list [cls "_patch_object.<locals>.<lambda>", t]) a o
def PatchObjectAt (t a : V) (o : PatchOpts) (w : World) (s : S) (y : R V) : Prop := (∀ u, t = .str u → Repr t w s y fun r s => y = (.error (builtinX "TypeError" [] (r ++ cs " must be the actual object to be patched, not a str")), s)) ∧
  ((∀ u, t ≠ .str u) → PatchWith (.cons (.meth (cs "_patch_object.<locals>.<lambda>")) (.cons t .nil)) a o w s y)
theorem patchObject_iff {t a o w s y} : PatchObjectAt t a o w s y ↔ y = patchObject t a o w s := by
  unfold PatchObjectAt patchObject; split
  · next u => exact Iff.trans ⟨fun l => l.1 u rfl, fun l => ⟨fun _ _ => l, fun q => absurd rfl (q u)⟩⟩ (by simp only [bind_run, raise_run]; exact repr_iff fun _ _ => Iff.rfl)
  · next n => exact Iff.trans ⟨fun l => l.2 fun u q => n u q, fun l => ⟨fun u q => absurd q (n u), fun _ => l⟩⟩ patchWith_iff
/-- A call without arguments of the lambda that patch.object and patch.multiple make as the getter (:1719, :1748): g is the lambda, as its place in the source and the target that it holds. -/
def getterRun (g : V) : M V := match g with | .cons _ (.cons t .nil) => return t | _ => raise badShape
def patchU (t : V) (o : PatchOpts) : M V := do let r ← unpackTwo (← call "_get_target" [t]); patchWith r.1 r.2 o
def PatchUAt (t : V) (o : PatchOpts) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_get_target" [t] s) y fun r s => UnpackTwo r w s y fun g a s => PatchWith g a o w s y
theorem patchU_iff {t o w s y} : PatchUAt t o w s y ↔ y = patchU t o w s := by unfold PatchUAt patchU; simp only [bind_run]; exact on_iff fun _ _ => unpackTwo_iff fun _ _ _ => patchWith_iff
/-- One patch of _patch_multiple, whose attribute_name is its attribute -/
def onePatch (g : V) (o : PatchOpts) (n : T) (v : V) : M V := do
  let p ← call "_patch" [g, .str n, v, dflt o.spec .none, dflt o.create (.bool false), dflt o.specSet .none, dflt o.auto .none, dflt o.callable .none, ← newM 0 (.dict .nil)]
  let _ ← setV p "attribute_name" (.str n)
  return p
def OnePatch (g : V) (o : PatchOpts) (n : T) (v : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := ∀ spec, Arg o.spec .none spec → ∀ create, Arg o.create (.bool false) create → ∀ specSet, Arg o.specSet .none specSet → ∀ auto, Arg o.auto .none auto → ∀ callable, Arg o.callable .none callable →
  On (w.ask "_patch" [g, .str n, v, spec, create, specSet, auto, callable, newV s 0 (.dict .nil)] s) y fun p s => Put p "attribute_name" (.str n) w s y fun s => K p s
theorem onePatch_iff {g o n v w s y K} {k : V → S → R V} (h : ∀ p s, K p s ↔ y = k p s) : OnePatch g o n v w s y K ↔ y = Then (onePatch g o n v w s) k := by
  unfold OnePatch onePatch; repeat rw [one_iff fun _ => arg_iff]
  simp only [bind_run, then_then, newM_run, pure_run, then_ok]; exact on_iff fun _ _ => put_iff fun _ _ => h _ _
def morePatches (g p : V) (o : PatchOpts) : Names → M V | [] => return p | x :: l => do let q ← onePatch g o x.1 x.2; let _ ← meth (← readP p "additional_patchers") "append" [q]; morePatches g p o l
def MorePatches (g p : V) (o : PatchOpts) (w : World) (y : R V) : Names → S → Prop | [], s => y = (.ok p, s) | x :: l, s => OnePatch g o x.1 x.2 w s y fun q s => ReadP p "additional_patchers" w s y fun a s => Meth a "append" [q] w s y fun _ s => MorePatches g p o w y l s
theorem morePatches_iff {g p o w y} : ∀ {l s}, MorePatches g p o w y l s ↔ y = morePatches g p o l w s
  | [], _ => Iff.rfl
  | x :: l, _ => by unfold MorePatches morePatches; simp only [bind_run]; exact onePatch_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => morePatches_iff
def multiNoneX : X := valueX (cs "Must supply at least one keyword argument with patch.multiple")
def multiWith (g : V) (o : PatchOpts) : M V := match o.kw with | [] => raise multiNoneX | x :: l => do morePatches g (← onePatch g o x.1 x.2) o l
def patchMultiple (t : V) (o : PatchOpts) : M V := match t with
  | .str u => do multiWith (← call "partial" [cls "pkgutil.resolve_name", .str u]) o
  | t => multiWith (V.list [cls "_patch_multiple.<locals>.<lambda>", t]) o
def MultiWith (g : V) (o : PatchOpts) (w : World) (s : S) (y : R V) : Prop := (o.kw = [] → y = (.error (builtinX "ValueError" [] (cs "Must supply at least one keyword argument with patch.multiple")), s)) ∧
  ∀ x l, o.kw = x :: l → OnePatch g o x.1 x.2 w s y fun p s => MorePatches g p o w y l s
theorem multiWith_iff {g o w s y} : MultiWith g o w s y ↔ y = multiWith g o w s := by
  unfold MultiWith multiWith; cases o.kw with
  | nil => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ _ q => by cases q⟩⟩
  | cons x l => exact Iff.trans ⟨fun g => g.2 x l rfl, fun g => ⟨fun q => (by cases q), fun _ _ q => by cases q; exact g⟩⟩ (by simp only [bind_run]; exact onePatch_iff fun _ _ => morePatches_iff)
def PatchMultipleAt (t : V) (o : PatchOpts) (w : World) (s : S) (y : R V) : Prop := (∀ u, t = .str u → On (w.ask "partial" [.meth (cs "pkgutil.resolve_name"), t] s) y fun g s => MultiWith g o w s y) ∧
  ((∀ u, t ≠ .str u) → MultiWith (.cons (.meth (cs "_patch_multiple.<locals>.<lambda>")) (.cons t .nil)) o w s y)
theorem patchMultiple_iff {t o w s y} : PatchMultipleAt t o w s y ↔ y = patchMultiple t o w s := by
  unfold PatchMultipleAt patchMultiple; split
  · next u => exact Iff.trans ⟨fun l => l.1 u rfl, fun l => ⟨fun _ _ => l, fun q => absurd rfl (q u)⟩⟩ (by simp only [bind_run]; exact on_iff fun _ _ => multiWith_iff)
  · next n => exact Iff.trans ⟨fun l => l.2 fun u q => n u q, fun l => ⟨fun u q => absurd q (n u), fun _ => l⟩⟩ multiWith_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut
