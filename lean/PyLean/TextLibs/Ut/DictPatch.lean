import PyLean.TextLibs.Ut.Kinds

/-! Lib/unittest/mock.py, CPython 3.15.2: _patch_dict (:1887-2008), _clear_dict and _patch_stopall (:2011-2023), with their laws. self, the dict and the list of active patches are objects whose attributes and methods are asked. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### What the functions share -/
/-- `d[k] = v` in a dict of the function: a key that is there keeps its place. -/
def putPair (k v : V) : List (V × V) → List (V × V) | [] => [(k, v)] | p :: l => if sameV p.1 k = true then (p.1, v) :: l else p :: putPair k v l
/-- `d[k]` for None, a bool, an int, and for a text with a text as k -/
def noKeyX (d : V) : X := match d with | .str _ => typeX (cs "string indices must be integers, not 'str'") | d => typeX (cs "'" ++ (typeName d ++ cs "' object is not subscriptable"))
/-- `d[k] = v` for the same: a text is a sequence, so an int as k is brought to a Py_ssize_t before the text is seen to take no items (Objects/abstract.c, PyObject_SetItem). -/
def noSetX (d k : V) : X := match d, k with
  | .str _, .int i => if -(2 : Int) ^ 63 ≤ i ∧ i < 2 ^ 63 then typeX (cs "'str' object does not support item assignment") else builtinX "IndexError" ["LookupError"] (cs "cannot fit 'int' into an index-sized integer")
  | d, _ => typeX (cs "'" ++ (typeName d ++ cs "' object does not support item assignment"))
def noDelX (d : V) : X := typeX (cs "'" ++ (typeName d ++ cs "' object does not support item deletion"))
/-- `d[k]`, for a key of d when d is a dict -/
def getItem (d k : V) : M V := match inner d with
  | .dict l => (match (pairsOf l).find? fun p => sameV p.1 k with | some p => return p.2 | none => raise badShape)
  | _ => if plain d = true then raise (noKeyX d) else call "[]" [d, k]
def GetItem (d k : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop :=
  (∀ l, inner d = .dict l → (∀ p, (pairsOf l).find? (fun p => sameV p.1 k) = some p → K p.2 s) ∧ ((pairsOf l).find? (fun p => sameV p.1 k) = none → y = (.error badShape, s))) ∧
  ((∀ l, inner d ≠ .dict l) → (plain d = true → y = (.error (noKeyX d), s)) ∧ (¬plain d = true → On (w.ask "[]" [d, k] s) y K))
theorem getItem_iff {d a w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : GetItem d a w s y K ↔ y = Then (getItem d a w s) k := by
  unfold GetItem getItem
  generalize inner d = e
  by_cases q : ∃ l, e = .dict l
  · obtain ⟨l, rfl⟩ := q
    refine Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ p => (by cases p; exact g), fun n => absurd rfl (n l)⟩⟩ ?_
    dsimp only
    cases (pairsOf l).find? fun p => sameV p.1 a with
    | none => exact ⟨fun g => g.2 rfl, fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩
    | some p => exact Iff.trans ⟨fun g => g.1 p rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => by cases q⟩⟩ (h _ _)
  · have n : ∀ l, e ≠ .dict l := fun l p => q ⟨l, p⟩
    refine Iff.trans ⟨fun g => g.2 n, fun g => ⟨fun l p => absurd p (n l), fun _ => g⟩⟩ ?_
    split
    · next l => exact absurd rfl (n l)
    · rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
/-- `original = {}; for key in keys: original[key] = d[key]`: a new dict -/
def copiedKeys (d : V) : List V → List (V × V) → M V | [], r => newM 0 (.dict (pairsV r)) | k :: l, r => do let v ← getItem d k; copiedKeys d l (putPair k v r)
def CopiedKeys (d : V) (w : World) (y : R V) (K : V → S → Prop) : List V → List (V × V) → S → Prop | [], r, s => K (newV s 0 (.dict (pairsV r))) s | k :: l, r, s => GetItem d k w s y fun v s => CopiedKeys d w y K l (putPair k v r) s
theorem copiedKeys_iff {d w y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l r s}, CopiedKeys d w y K l r s ↔ y = Then (copiedKeys d l r w s) k
  | [], _, _ => h _ _
  | a :: l, _, _ => by unfold CopiedKeys copiedKeys; rw [bind_run, then_then]; exact getItem_iff fun _ _ => copiedKeys_iff h
/-- `for key in keys: d[key] = src[key]` -/
def filledKeys (d src : V) : List V → M V | [] => return .none | k :: l => do let v ← getItem src k; if plain d = true then raise (noSetX d k) else do let _ ← call "[]=" [d, k, v]; filledKeys d src l
def FilledKeys (d src : V) (w : World) (y : R V) (K : S → Prop) : List V → S → Prop
  | [], s => K s
  | k :: l, s => GetItem src k w s y fun v s => (plain d = true → y = (.error (noSetX d k), s)) ∧ (¬plain d = true → On (w.ask "[]=" [d, k, v] s) y fun _ s => FilledKeys d src w y K l s)
theorem filledKeys_iff {d c w y K} {k : V → S → R V} (h : ∀ v s, K s ↔ y = k v s) : ∀ {l s}, FilledKeys d c w y K l s ↔ y = Then (filledKeys d c l w s) k
  | [], _ => h _ _
  | a :: l, _ => by unfold FilledKeys filledKeys; simp only [bind_run, ite_run, then_then, then_ite]; exact getItem_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => filledKeys_iff h)
/-- `try: d.update(src) except AttributeError:` one key after the other -/
def updateM (d src : V) : M V := fun w s => Else (meth d "update" [src] w s) ["AttributeError"] (fun _ s => (do let _ ← filledKeys d src (← iterM src); return .none : M V) w s) fun _ s => (.ok .none, s)
def UpdateAt (d src : V) (w : World) (s : S) (y : R V) : Prop := ∀ r, (Meth d "update" [src] w s r fun v s => r = (.ok v, s)) → Or r ["AttributeError"] y (fun _ s => Iter src w s y fun l s => FilledKeys d src w y (fun s => y = (.ok .none, s)) l s) fun _ s => y = (.ok .none, s)
theorem updateM_iff {d c w s y} : UpdateAt d c w s y ↔ y = updateM d c w s := by
  unfold UpdateAt updateM; rw [one_iff fun _ => meth_last]
  refine or_iff (fun _ _ => ?_) fun _ _ => Iff.rfl
  simp only [bind_run, then_then, pure_run]; exact iter_iff fun _ _ => filledKeys_iff (k := fun _ s => (.ok .none, s)) fun _ _ => Iff.rfl
/-- What leaves `try: r finally: o.n()` -/
def behindTry (o : V) (n : String) (r : R V) (w : World) : R V := Then (meth o n [] w r.2) fun _ s => (r.1, s)
def BehindTry (o : V) (n : String) (r y : R V) (w : World) : Prop := Meth o n [] w r.2 y fun _ s => y = (r.1, s)
theorem behindTry_iff {o n r y w} : BehindTry o n r y w ↔ y = behindTry o n r w := meth_iff fun _ _ => Iff.rfl

/-! ### __init__, __call__ and the decorators (:1887-1936) -/
structure DictArgs where
  dict : V
  values : Option V := none
  clear : Option V := none
  kw : Names := []
def pdInit (o : V) (a : DictArgs) : M V := do
  let _ ← setV o "in_dict" a.dict
  let d ← call "dict" [dflt a.values .nil]
  let _ ← setV o "values" d
  let _ ← meth (← readP o "values") "update" [dictV a.kw]
  let _ ← setV o "clear" (dflt a.clear (.bool false)); let _ ← setV o "_original" .none
  return .none
def PdInitAt (o : V) (a : DictArgs) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg a.values .nil v → ∀ c, Arg a.clear (.bool false) c → Put o "in_dict" a.dict w s y fun s => On (w.ask "dict" [v] s) y fun d s => Put o "values" d w s y fun s =>
  ReadP o "values" w s y fun d s => Meth d "update" [dictV a.kw] w s y fun _ s => Put o "clear" c w s y fun s => Put o "_original" .none w s y fun s => y = (.ok .none, s)
theorem pdInit_iff {o a w s y} : PdInitAt o a w s y ↔ y = pdInit o a w s := by
  unfold PdInitAt pdInit; repeat rw [one_iff fun _ => arg_iff]
  simp only [bind_run, pure_run]; exact put_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => put_iff fun _ _ => putNone
def pdCall (o f : V) : M V := do
  if (← isA "isinstance" [f, cls "type"]) = true then meth o "decorate_class" [f]
  else if (← isA "inspect.iscoroutinefunction" [f]) = true then meth o "decorate_async_callable" [f] else meth o "decorate_callable" [f]
def PdCallAt (o f : V) (w : World) (s : S) (y : R V) : Prop := IsA "isinstance" [f, .meth (cs "type")] w s y fun b s => (b = true → Meth o "decorate_class" [f] w s y fun v s => y = (.ok v, s)) ∧
  (¬b = true → IsA "inspect.iscoroutinefunction" [f] w s y fun b s => (b = true → Meth o "decorate_async_callable" [f] w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → Meth o "decorate_callable" [f] w s y fun v s => y = (.ok v, s)))
theorem pdCall_iff {o f w s y} : PdCallAt o f w s y ↔ y = pdCall o f w s := by unfold PdCallAt pdCall; simp only [bind_run, ite_run]; exact isA_iff fun _ _ => if_iff meth_last (isA_iff fun _ _ => if_iff meth_last meth_last)
/-- `wraps(f)(_inner)`; the function _inner is known by its place, and by the self and the f that it holds. -/
def pdDecorate (name : String) (o f : V) : M V := do let d ← call "wraps" [f]; callV d [V.list [cls name, o, f]]
def PdDecorateAt (name : String) (o f : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "wraps" [f] s) y fun d s => Called d [.cons (.meth (cs name)) (.cons o (.cons f .nil))] [] w s y fun v s => y = (.ok v, s)
theorem pdDecorate_iff {n o f w s y} : PdDecorateAt n o f w s y ↔ y = pdDecorate n o f w s := by unfold PdDecorateAt pdDecorate; rw [bind_run]; exact on_iff fun _ _ => called_end
/-- A call of _inner -/
def pdInner (o f : V) (args : List V) (kw : Names) : M V := do let _ ← meth o "_patch_dict"; fun w s => behindTry o "_unpatch_dict" (callV f args kw w s) w
def PdInnerAt (o f : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := Meth o "_patch_dict" [] w s y fun _ s => ∀ r, (Called f args kw w s r fun v s => r = (.ok v, s)) → BehindTry o "_unpatch_dict" r y w
theorem pdInner_iff {o f a k w s y} : PdInnerAt o f a k w s y ↔ y = pdInner o f a k w s := by unfold PdInnerAt pdInner; rw [bind_run]; exact meth_iff fun _ _ => (one_iff fun _ => called_end).trans behindTry_iff
/-- What awaiting a call of the async _inner gives -/
def pdInnerA (o f : V) (args : List V) (kw : Names) : M V := fun w s => coroStop ((do let _ ← meth o "_patch_dict"; fun w s => behindTry o "_unpatch_dict" ((do awaitM (← callV f args kw)) w s) w : M V) w s)
def PdInnerAAt (o f : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := ∀ z, (Meth o "_patch_dict" [] w s z fun _ s => ∀ r, (Called f args kw w s r fun v s => Awaited v w s r fun v s => r = (.ok v, s)) → BehindTry o "_unpatch_dict" r z w) → CoroStop z y
theorem pdInnerA_iff {o f a k w s y} : PdInnerAAt o f a k w s y ↔ y = pdInnerA o f a k w s := by
  unfold PdInnerAAt pdInnerA; refine (one_iff fun z => ?_).trans coroStop_iff
  rw [bind_run]; refine meth_iff fun _ s => (one_iff fun r => ?_).trans behindTry_iff
  rw [bind_run]; exact called_iff fun _ _ => awaited_last
/-- p is the function patch, whose TEST_PREFIX is asked for each name. -/
def pdClassStep (c : Kinds) (o klass p : V) (n : T) : M Unit := do
  let v ← readN klass n
  let q ← readP p "TEST_PREFIX"
  if (← prefixM c n q) = true then do
    if (← hasM v "__call__") = true then do
      let a ← readP o "in_dict"; let b ← readP o "values"; let c ← readP o "clear"
      let d ← call "_patch_dict" [a, b, c]
      let r ← callV d [v]
      let _ ← call "setattr" [klass, .str n, r]
      return ()
    else return ()
  else return ()
def PdClassStep {β : Type} (k : Kinds) (o klass p : V) (w : World) (y : R β) (n : T) (s : S) (K : S → Prop) : Prop := ReadN klass n w s y fun v s => ReadP p "TEST_PREFIX" w s y fun q s => PrefixAt k n q s y fun b s =>
  (b = true → Has v "__call__" w s y fun b s => (b = true → ReadP o "in_dict" w s y fun a s => ReadP o "values" w s y fun b s => ReadP o "clear" w s y fun c s => On (w.ask "_patch_dict" [a, b, c] s) y fun d s => Called d [v] [] w s y fun r s =>
    On (w.ask "setattr" [klass, .str n, r] s) y fun _ s => K s) ∧ (¬b = true → K s)) ∧ (¬b = true → K s)
theorem pdClassStep_iff {β : Type} {d o c p w} {y : R β} {n s K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : PdClassStep d o c p w y n s K ↔ y = Then (pdClassStep d o c p n w s) k := by
  unfold PdClassStep pdClassStep; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact readN_iff fun _ _ => readP_iff fun _ _ => prefixAt_iff fun _ _ => if_iff (has_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => called_iff fun _ _ => on_iff fun _ _ => h _) (h _)) (h _)
def namesT (l : List V) : M (List T) := match l.mapM (fun v => match v with | .str t => some t | _ => none) with | some r => pure r | none => raise badShape
def NamesT {β : Type} (l : List V) (s : S) (y : R β) (K : List T → Prop) : Prop := (∀ r : List T, l = r.map .str → K r) ∧ ((¬∃ r : List T, l = r.map .str) → y = (.error badShape, s))
theorem mapM_str : ∀ {l : List V} {r : List T}, l.mapM (fun v => match v with | .str t => some t | _ => none) = some r ↔ l = r.map .str
  | [], r => by cases r <;> simp
  | v :: l, r => by
    rw [List.mapM_cons]
    cases v with
    | str t =>
      cases r with
      | nil => cases h : l.mapM (fun v => match v with | .str t => some t | _ => none) <;> simp [h]
      | cons a r =>
        have ih := mapM_str (l := l) (r := r)
        cases h : l.mapM (fun v => match v with | .str t => some t | _ => none) with
        | none => rw [h] at ih; simp only [reduceCtorEq, false_iff] at ih; simp [h, ih]
        | some q => rw [h] at ih; simp only [Option.some.injEq] at ih; simp [h, ih]
    | _ => cases r <;> simp
theorem namesT_iff {β : Type} {l s} {y : R β} {K} {k : List T → S → R β} {w} (h : ∀ r, K r ↔ y = k r s) : NamesT l s y K ↔ y = Then (namesT l w s) k := by
  unfold NamesT namesT
  cases q : l.mapM (fun v => match v with | .str t => some t | _ => none) with
  | none => exact ⟨fun g => g.2 fun ⟨r, e⟩ => (by rw [mapM_str.2 e] at q; cases q), fun g => ⟨fun r e => (by rw [mapM_str.2 e] at q; cases q), fun _ => g⟩⟩
  | some r =>
    refine Iff.trans ⟨fun g => g.1 r (mapM_str.1 q), fun g => ⟨fun r' e => ?_, fun n => absurd ⟨r, mapM_str.1 q⟩ n⟩⟩ (h r)
    rw [mapM_str.2 e] at q; cases q; exact g
def pdClassAll (c : Kinds) (o klass p : V) : List T → M Unit | [] => return () | n :: l => do pdClassStep c o klass p n; pdClassAll c o klass p l
def PdClassAll {β : Type} (c : Kinds) (o klass p : V) (w : World) (y : R β) (K : S → Prop) : List T → S → Prop | [], s => K s | n :: l, s => PdClassStep c o klass p w y n s (PdClassAll c o klass p w y K l)
theorem pdClassAll_iff {β : Type} {d o c p w} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : ∀ {l s}, PdClassAll d o c p w y K l s ↔ y = Then (pdClassAll d o c p l w s) k
  | [], _ => h _
  | n :: l, _ => by unfold PdClassAll pdClassAll; rw [bind_run, then_then]; exact pdClassStep_iff fun _ => pdClassAll_iff h
def pdClass (c : Kinds) (o klass p : V) : M V := do pdClassAll c o klass p (← namesT (← iterM (← call "dir" [klass]))); return klass
def PdClassAt (c : Kinds) (o klass p : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "dir" [klass] s) y fun d s => Iter d w s y fun l s => NamesT l s y fun l => PdClassAll c o klass p w y (fun s => y = (.ok klass, s)) l s
theorem pdClass_iff {d o c p w s y} : PdClassAt d o c p w s y ↔ y = pdClass d o c p w s := by
  unfold PdClassAt pdClass; simp only [bind_run, pure_run]; exact on_iff fun _ _ => iter_iff fun _ _ => namesT_iff fun _ => pdClassAll_iff (k := fun _ s => (.ok c, s)) fun _ => Iff.rfl

/-! ### __enter__, _patch_dict, _unpatch_dict, __exit__, start, stop (:1939-2008) -/
def pdEnter (o : V) : M V := do let _ ← meth o "_patch_dict"; readP o "in_dict"
def PdEnterAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "_patch_dict" [] w s y fun _ s => ReadP o "in_dict" w s y fun v s => y = (.ok v, s)
theorem pdEnter_iff {o w s y} : PdEnterAt o w s y ↔ y = pdEnter o w s := by unfold PdEnterAt pdEnter; rw [bind_run]; exact meth_iff fun _ _ => readP_last
/-- The copy that is kept -/
def original (d : V) : M V := tryX (meth d "copy") ["AttributeError"] fun _ => do copiedKeys d (← iterM d) []
def OriginalAt (d : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := ∀ r, (Meth d "copy" [] w s r fun v s => r = (.ok v, s)) → Or r ["AttributeError"] y (fun _ s => Iter d w s y fun l s => CopiedKeys d w y K l [] s) K
theorem original_iff {d w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : OriginalAt d w s y K ↔ y = Then (original d w s) k := by
  unfold OriginalAt original; rw [one_iff fun _ => meth_last]; simp only [bind_run, try_run, then_else, then_then]
  exact or_iff (fun _ _ => iter_iff fun _ _ => copiedKeys_iff h) h
def pdPatch (o : V) : M V := do
  let values ← readP o "values"
  if (← isA "isinstance" [← readP o "in_dict", cls "str"]) = true then do let d ← call "pkgutil.resolve_name" [← readP o "in_dict"]; let _ ← setV o "in_dict" d; go values else go values
where go (values : V) : M V := do
  let d ← readP o "in_dict"
  let c ← readP o "clear"
  let l ← original d
  let _ ← setV o "_original" l
  if (← truthM c) = true then do let _ ← call "_clear_dict" [d]; updateM d values else updateM d values
def PdPatchAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "values" w s y fun values s =>
  let go := fun s => ReadP o "in_dict" w s y fun d s => ReadP o "clear" w s y fun c s => OriginalAt d w s y fun l s => Put o "_original" l w s y fun s => Truth c w s y fun b s => (b = true → On (w.ask "_clear_dict" [d] s) y fun _ s => UpdateAt d values w s y) ∧ (¬b = true → UpdateAt d values w s y)
  ReadP o "in_dict" w s y fun d s => IsA "isinstance" [d, .meth (cs "str")] w s y fun b s => (b = true → ReadP o "in_dict" w s y fun d s => On (w.ask "pkgutil.resolve_name" [d] s) y fun d s => Put o "in_dict" d w s y go) ∧ (¬b = true → go s)
theorem pdPatch_iff {o w s y} : PdPatchAt o w s y ↔ y = pdPatch o w s := by
  have go : ∀ v s, (ReadP o "in_dict" w s y fun d s => ReadP o "clear" w s y fun c s => OriginalAt d w s y fun l s => Put o "_original" l w s y fun s => Truth c w s y fun b s => (b = true → On (w.ask "_clear_dict" [d] s) y fun _ s => UpdateAt d v w s y) ∧ (¬b = true → UpdateAt d v w s y)) ↔ y = pdPatch.go o v w s := fun v s => by
    unfold pdPatch.go; simp only [bind_run, ite_run]
    exact readP_iff fun _ _ => readP_iff fun _ _ => original_iff fun _ _ => put_iff fun _ _ => truth_iff fun _ _ => if_iff (on_iff fun _ _ => updateM_iff) updateM_iff
  unfold PdPatchAt pdPatch; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => isA_iff fun _ _ => if_iff (readP_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => go _ _) (go _ _)
def pdUnpatch (o : V) : M V := do let d ← readP o "in_dict"; let l ← readP o "_original"; let _ ← call "_clear_dict" [d]; updateM d l
def PdUnpatchAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "in_dict" w s y fun d s => ReadP o "_original" w s y fun l s => On (w.ask "_clear_dict" [d] s) y fun _ s => UpdateAt d l w s y
theorem pdUnpatch_iff {o w s y} : PdUnpatchAt o w s y ↔ y = pdUnpatch o w s := by unfold PdUnpatchAt pdUnpatch; simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => updateM_iff
def pdExit (o : V) (_args : List V) : M V := do if (← readP o "_original") ≠ .none then do let _ ← meth o "_unpatch_dict"; return .bool false else return .bool false
def PdExitAt (o : V) (_args : List V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_original" w s y fun l s => (l ≠ .none → Meth o "_unpatch_dict" [] w s y fun _ s => y = (.ok (.bool false), s)) ∧ (¬l ≠ .none → y = (.ok (.bool false), s))
theorem pdExit_iff {o a w s y} : PdExitAt o a w s y ↔ y = pdExit o a w s := by unfold PdExitAt pdExit; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => if_iff (meth_iff fun _ _ => Iff.rfl) Iff.rfl
/-- active is _patch._active_patches. -/
def pdStart (o active : V) : M V := do let r ← meth o "__enter__"; let _ ← meth active "append" [o]; return r
def PdStartAt (o active : V) (w : World) (s : S) (y : R V) : Prop := Meth o "__enter__" [] w s y fun r s => Meth active "append" [o] w s y fun _ s => y = (.ok r, s)
theorem pdStart_iff {o a w s y} : PdStartAt o a w s y ↔ y = pdStart o a w s := by unfold PdStartAt pdStart; simp only [bind_run]; exact meth_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
def pdStop (o active : V) : M V := fun w s => Else (meth active "remove" [o] w s) ["ValueError"] (fun _ s => (.ok .none, s)) fun _ s => meth o "__exit__" [.none, .none, .none] w s
def PdStopAt (o active : V) (w : World) (s : S) (y : R V) : Prop := ∀ r, (Meth active "remove" [o] w s r fun v s => r = (.ok v, s)) → Or r ["ValueError"] y (fun _ s => y = (.ok .none, s)) fun _ s => Meth o "__exit__" [.none, .none, .none] w s y fun v s => y = (.ok v, s)
theorem pdStop_iff {o a w s y} : PdStopAt o a w s y ↔ y = pdStop o a w s := by unfold PdStopAt pdStop; rw [one_iff fun _ => meth_last]; exact or_iff (fun _ _ => Iff.rfl) fun _ _ => meth_last

/-! ### _clear_dict, _patch_stopall (:2011-2023) -/
def droppedKeys (d : V) : List V → M V | [] => return .none | k :: l => do if plain d = true then raise (noDelX d) else do let _ ← call "del []" [d, k]; droppedKeys d l
def DroppedKeys (d : V) (w : World) (y : R V) : List V → S → Prop | [], s => y = (.ok .none, s) | k :: l, s => (plain d = true → y = (.error (noDelX d), s)) ∧ (¬plain d = true → On (w.ask "del []" [d, k] s) y fun _ s => DroppedKeys d w y l s)
theorem droppedKeys_iff {d w y} : ∀ {l s}, DroppedKeys d w y l s ↔ y = droppedKeys d l w s
  | [], _ => Iff.rfl
  | a :: l, _ => by unfold DroppedKeys droppedKeys; simp only [bind_run, ite_run]; exact if_iff Iff.rfl (on_iff fun _ _ => droppedKeys_iff)
def clearDict (d : V) : M V := fun w s => Else (meth d "clear" [] w s) ["AttributeError"] (fun _ s => (do droppedKeys d (← iterM d) : M V) w s) fun _ s => (.ok .none, s)
def ClearDictAt (d : V) (w : World) (s : S) (y : R V) : Prop := ∀ r, (Meth d "clear" [] w s r fun v s => r = (.ok v, s)) → Or r ["AttributeError"] y (fun _ s => Iter d w s y fun l s => DroppedKeys d w y l s) fun _ s => y = (.ok .none, s)
theorem clearDict_iff {d w s y} : ClearDictAt d w s y ↔ y = clearDict d w s := by
  unfold ClearDictAt clearDict; rw [one_iff fun _ => meth_last]; exact or_iff (fun _ _ => by rw [bind_run]; exact iter_iff fun _ _ => droppedKeys_iff) fun _ _ => Iff.rfl
/-- none: before the loop; else the iterator, which is asked for one patch at a time. -/
def stopStep (active : V) : Option V → M (Option V ⊕ V)
  | none => do let i ← call "reversed" [active]; return .inl (some i)
  | some i => fun w s => Else (w.ask "next" [i] s) ["StopIteration"] (fun _ s => (.ok (.inr .none), s)) fun p s => Then (meth p "stop" [] w s) fun _ s => (.ok (.inl (some i)), s)
def StopStepAt (active : V) (w : World) (a : Option V) (s : S) (x : R (Option V ⊕ V)) : Prop := match a with
  | none => On (w.ask "reversed" [active] s) x fun i s => x = (.ok (.inl (some i)), s)
  | some i => Or (w.ask "next" [i] s) ["StopIteration"] x (fun _ s => x = (.ok (.inr .none), s)) fun p s => Meth p "stop" [] w s x fun _ s => x = (.ok (.inl (some i)), s)
theorem stopStep_iff {active} (w a s x) : StopStepAt active w a s x ↔ x = stopStep active a w s := by
  cases a with
  | none => unfold StopStepAt stopStep; dsimp only; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
  | some i => unfold StopStepAt stopStep; exact or_iff (fun _ _ => Iff.rfl) fun _ _ => meth_iff fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut
