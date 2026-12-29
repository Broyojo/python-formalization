import PyLean.TextLibs.Ut.Patch

/-! Lib/unittest/mock.py:1462-1684, CPython 3.15.2: _patch.get_original, `__enter__`, `__exit__`, with their laws. start and stop are pdStart and pdStop. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### get_original (:1462-1483) -/
/-- What is behind the search: local says whether the name is in the __dict__ of the target. builtins is the set _builtins. -/
def goEnd (o builtins target name original : V) (loc : Bool) : M V := do
  let fin : M V := do
    if (← truthM (← readP o "create")) = false then
      if original = defaultV then do raise (attrX ((← strM target) ++ (cs " does not have the attribute " ++ (← reprM name)))) else return V.list [original, .bool loc]
    else return V.list [original, .bool loc]
  if (← inM name builtins) = true then do
    if (← isA "isinstance" [target, cls "ModuleType"]) = true then do let _ ← setV o "create" (.bool true); fin else fin
  else fin
/-- `d[n]` for d = `target.__dict__`: a dict, or an object that is asked (that of a class is a mappingproxy). An instance of a subclass of str is found by its text. The text of the KeyError is not looked at by get_original. -/
def ownItem (c : Kinds) (d n : V) : M V := match inner d with
  | .dict l => (match hashOf c n with
    | some e => raise (keyFail c n e)
    | none => (match (pairsOf l).find? fun p => keyEq (c.key p.1) (c.key n) with | some p => return p.2 | none => raise (builtinX "KeyError" ["LookupError"])))
  | _ => match d with | .str t => textAt t n (c.of n) | d => if plain d = true then raise (noKeyX d) else call "[]" [d, n]
def OwnItem (c : Kinds) (d n : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop :=
  (∀ l, inner d = .dict l → (∀ e, hashOf c n = some e → KeyFails c n e s y) ∧
    (hashOf c n = none → (∀ p, (pairsOf l).find? (fun p => keyEq (c.key p.1) (c.key n)) = some p → K p.2 s) ∧ ((pairsOf l).find? (fun p => keyEq (c.key p.1) (c.key n)) = none → y = (.error (builtinX "KeyError" ["LookupError"]), s)))) ∧
  ((∀ l, inner d ≠ .dict l) → (∀ t, d = .str t → TextAt t n (c.of n) s y fun v => K v s) ∧ ((∀ t, d ≠ .str t) → (plain d = true → y = (.error (typeX (cs "'" ++ (typeName d ++ cs "' object is not subscriptable"))), s)) ∧ (¬plain d = true → On (w.ask "[]" [d, n] s) y K)))
theorem ownItem_iff {c d a w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : OwnItem c d a w s y K ↔ y = Then (ownItem c d a w s) k := by
  unfold OwnItem ownItem
  have o : ((∀ t, d = .str t → TextAt t a (c.of a) s y fun v => K v s) ∧ ((∀ t, d ≠ .str t) → (plain d = true → y = (.error (typeX (cs "'" ++ (typeName d ++ cs "' object is not subscriptable"))), s)) ∧ (¬plain d = true → On (w.ask "[]" [d, a] s) y K))) ↔
      y = Then ((match d with | .str t => textAt t a (c.of a) | d => if plain d = true then raise (noKeyX d) else call "[]" [d, a] : M V) w s) k := by
    cases d with
    | str t => exact Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun n => absurd rfl (n t)⟩⟩ (textAt_iff fun _ => h _ _)
    | _ => exact Iff.trans ⟨fun g => g.2 fun _ q => (by cases q), fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩ (by dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h))
  generalize inner d = e
  by_cases q : ∃ l, e = .dict l
  · obtain ⟨l, rfl⟩ := q
    refine Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ p => (by cases p; exact g), fun n => absurd rfl (n l)⟩⟩ ?_
    dsimp only
    rw [opt_iff]
    cases hashOf c a with
    | some t => exact keyFails_iff
    | none =>
      dsimp only; rw [opt_iff]
      cases (pairsOf l).find? fun p => keyEq (c.key p.1) (c.key a) with
      | none => exact Iff.rfl
      | some p => exact h _ _
  · have n : ∀ l, e ≠ .dict l := fun l p => q ⟨l, p⟩
    refine Iff.trans ⟨fun g => g.2 n, fun g => ⟨fun l p => absurd p (n l), fun _ => g⟩⟩ ?_
    split
    · next l => exact absurd rfl (n l)
    · exact o
def getOriginal (c : Kinds) (o builtins : V) : M V := do
  let target ← meth o "getter"
  let name ← readP o "attribute"
  fun w s => Else ((do ownItem c (← readP target "__dict__") name : M V) w s) ["AttributeError", "KeyError"]
    (fun _ s => (do goEnd o builtins target name (← attrD c target name) false : M V) w s) fun v s => goEnd o builtins target name v true w s
def GoEnd (o builtins target name original : V) (loc : Bool) (w : World) (s : S) (y : R V) : Prop :=
  let Fin := fun s => ReadP o "create" w s y fun c s => Truth c w s y fun b s =>
    (b = false → (original = .meth (cs "DEFAULT") → Str target w s y fun t s => Repr name w s y fun n s => y = (.error (builtinX "AttributeError" [] (t ++ (cs " does not have the attribute " ++ n))), s)) ∧
      (¬original = .meth (cs "DEFAULT") → y = (.ok (V.list [original, .bool loc]), s))) ∧ (¬b = false → y = (.ok (V.list [original, .bool loc]), s))
  InAt name builtins w s y fun b s => (b = true → IsA "isinstance" [target, .meth (cs "ModuleType")] w s y fun b s => (b = true → Put o "create" (.bool true) w s y Fin) ∧ (¬b = true → Fin s)) ∧ (¬b = true → Fin s)
theorem goEnd_iff {o b t n v l w s y} : GoEnd o b t n v l w s y ↔ y = goEnd o b t n v l w s := by
  unfold GoEnd goEnd; simp only [bind_run, ite_run, pure_run, raise_run]
  exact in_iff fun _ _ => if_iff (isA_iff fun _ _ => if_iff (put_iff fun _ _ => readP_iff fun _ _ => truth_iff fun _ _ => if_iff (if_iff (str_iff fun _ _ => repr_iff fun _ _ => Iff.rfl) Iff.rfl) Iff.rfl)
    (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (if_iff (str_iff fun _ _ => repr_iff fun _ _ => Iff.rfl) Iff.rfl) Iff.rfl)) (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (if_iff (str_iff fun _ _ => repr_iff fun _ _ => Iff.rfl) Iff.rfl) Iff.rfl)
def GetOriginalAt (c : Kinds) (o builtins : V) (w : World) (s : S) (y : R V) : Prop := Meth o "getter" [] w s y fun target s => ReadP o "attribute" w s y fun name s =>
  ∀ r : R V, ReadP target "__dict__" w s r (fun d s => OwnItem c d name w s r fun v s => r = (.ok v, s)) → Or r ["AttributeError", "KeyError"] y (fun _ s => AttrD c target name w s y fun v s => GoEnd o builtins target name v false w s y) fun v s => GoEnd o builtins target name v true w s y
theorem getOriginal_iff {c o b w s y} : GetOriginalAt c o b w s y ↔ y = getOriginal c o b w s := by
  unfold GetOriginalAt getOriginal; rw [bind_run]
  refine meth_iff fun t s => ?_
  rw [bind_run]; refine readP_iff fun n s => ?_
  have q : ∀ r : R V, ReadP t "__dict__" w s r (fun d s => OwnItem c d n w s r fun v s => r = (.ok v, s)) ↔ r = (do ownItem c (← readP t "__dict__") n : M V) w s := fun r => by
    rw [bind_run]; exact readP_iff fun _ _ => (ownItem_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
  rw [one_iff q]; refine or_iff (fun _ _ => ?_) fun _ _ => goEnd_iff
  rw [bind_run]; exact attrD_iff fun _ _ => goEnd_iff

/-! ### __exit__ (:1644-1666) -/
def docNames : List T := ["__doc__", "__module__", "__defaults__", "__annotations__", "__kwdefaults__"].map cs
/-- `v in (…)` for a tuple of texts: another object is compared with each. -/
def isAmong (v : V) : List T → M Bool | [] => return false | n :: l => do if (← truthM (← eqM v (.str n))) = true then return true else isAmong v l
def IsAmong (v : V) (w : World) (y : R V) (K : Bool → S → Prop) : List T → S → Prop | [], s => K false s | n :: l, s => Compared v (.str n) w s y fun r s => Truth r w s y fun b s => (b = true → K true s) ∧ (¬b = true → IsAmong v w y K l s)
theorem isAmong_iff {v w y K} {k : Bool → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l s}, IsAmong v w y K l s ↔ y = Then (isAmong v l w s) k
  | [], _ => h _ _
  | n :: l, _ => by unfold IsAmong isAmong; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact compared_iff fun _ _ => truth_iff fun _ _ => if_iff (h _ _) (isAmong_iff h)
def peClose (o : V) (args : List V) : M V := do
  let _ ← call "delattr" [o, st "temp_original"]; let _ ← call "delattr" [o, st "is_local"]; let _ ← call "delattr" [o, st "target"]
  let x ← readP o "_exit_stack"
  let _ ← call "delattr" [o, st "_exit_stack"]
  let _ ← setV o "is_started" (.bool false)
  meth x "__exit__" args
def peBack (o : V) (args : List V) : M V := do let _ ← call "setattr" [← readP o "target", ← readP o "attribute", ← readP o "temp_original"]; peClose o args
/-- `v in l` for a tuple of texts: a text or an instance of a subclass of str by its text, an object is asked, and any other value (bytes, a tuple, a class) is equal to none of them. -/
def amongM (k : Kinds) (v : V) (l : List T) : M Bool := match k.see v with | .str t => return decide (t ∈ l) | .obj _ => isAmong v l | _ => return false
def AmongAt (k : Kinds) (v : V) (w : World) (y : R V) (K : Bool → S → Prop) (l : List T) (s : S) : Prop := (∀ t, k.see v = .str t → (t ∈ l → K true s) ∧ (t ∉ l → K false s)) ∧
  ((∀ t, k.see v ≠ .str t) → ((∃ n, k.see v = .obj n) → IsAmong v w y K l s) ∧ ((∀ n, k.see v ≠ .obj n) → K false s))
theorem amongM_iff {c v w y K l s} {k : Bool → S → R V} (h : ∀ b s, K b s ↔ y = k b s) : AmongAt c v w y K l s ↔ y = Then (amongM c v l w s) k := by
  unfold AmongAt amongM
  generalize c.see v = u
  cases u with
  | str t =>
    refine Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => absurd rfl (q t)⟩⟩ ?_
    refine (if_iff (h _ _) (h _ _)).trans ?_
    by_cases q : t ∈ l <;> simp only [q, if_true, if_false, decide_true, decide_false, pure_run, then_ok]
  | obj n => exact ⟨fun g => (isAmong_iff h).1 ((g.2 fun _ q => by cases q).1 ⟨n, rfl⟩), fun g => ⟨fun _ q => (by cases q), fun _ => ⟨fun _ => (isAmong_iff h).2 g, fun q => absurd rfl (q n)⟩⟩⟩
  | _ => exact ⟨fun g => (h _ _).1 ((g.2 fun _ q => by cases q).2 fun _ q => by cases q), fun g => ⟨fun _ q => (by cases q), fun _ => ⟨fun ⟨_, q⟩ => (by cases q), fun _ => (h _ _).2 g⟩⟩⟩
def peDrop (c : Kinds) (o : V) (args : List V) : M V := do
  let _ ← call "delattr" [← readP o "target", ← readP o "attribute"]
  if (← truthM (← readP o "create")) = false then do
    let t ← readP o "target"; let a ← readP o "attribute"
    if (← hasV c t a) = false then peBack o args
    else do if (← amongM c (← readP o "attribute") docNames) = true then peBack o args else peClose o args
  else peClose o args
def peExit (c : Kinds) (o : V) (args : List V) : M V := do
  if (← truthM (← readP o "is_started")) = false then return .none
  else if (← truthM (← readP o "is_local")) = true then do if (← readP o "temp_original") ≠ defaultV then peBack o args else peDrop c o args
  else peDrop c o args
def PeClose (o : V) (args : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "delattr" [o, .str (cs "temp_original")] s) y fun _ s => On (w.ask "delattr" [o, .str (cs "is_local")] s) y fun _ s => On (w.ask "delattr" [o, .str (cs "target")] s) y fun _ s =>
  ReadP o "_exit_stack" w s y fun x s => On (w.ask "delattr" [o, .str (cs "_exit_stack")] s) y fun _ s => Put o "is_started" (.bool false) w s y fun s => Meth x "__exit__" args w s y fun v s => y = (.ok v, s)
theorem peClose_iff {o a w s y} : PeClose o a w s y ↔ y = peClose o a w s := by unfold PeClose peClose; simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => meth_last
def PeBack (o : V) (args : List V) (w : World) (s : S) (y : R V) : Prop := ReadP o "target" w s y fun t s => ReadP o "attribute" w s y fun a s => ReadP o "temp_original" w s y fun v s => On (w.ask "setattr" [t, a, v] s) y fun _ s => PeClose o args w s y
theorem peBack_iff {o a w s y} : PeBack o a w s y ↔ y = peBack o a w s := by unfold PeBack peBack; simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => peClose_iff
def PeDrop (k : Kinds) (o : V) (args : List V) (w : World) (s : S) (y : R V) : Prop := ReadP o "target" w s y fun t s => ReadP o "attribute" w s y fun a s => On (w.ask "delattr" [t, a] s) y fun _ s => ReadP o "create" w s y fun c s => Truth c w s y fun b s =>
  (b = false → ReadP o "target" w s y fun t s => ReadP o "attribute" w s y fun a s => HasV k t a w s y fun b s => (b = false → PeBack o args w s y) ∧ (¬b = false → ReadP o "attribute" w s y fun a s =>
    AmongAt k a w y (fun b s => (b = true → PeBack o args w s y) ∧ (¬b = true → PeClose o args w s y)) (["__doc__", "__module__", "__defaults__", "__annotations__", "__kwdefaults__"].map cs) s)) ∧ (¬b = false → PeClose o args w s y)
theorem peDrop_iff {c o a w s y} : PeDrop c o a w s y ↔ y = peDrop c o a w s := by
  unfold PeDrop peDrop; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => hasV_iff fun _ _ => if_iff peBack_iff (readP_iff fun _ _ => amongM_iff fun _ _ => if_iff peBack_iff peClose_iff)) peClose_iff
def PeExitAt (c : Kinds) (o : V) (args : List V) (w : World) (s : S) (y : R V) : Prop := ReadP o "is_started" w s y fun v s => Truth v w s y fun b s => (b = false → y = (.ok .none, s)) ∧ (¬b = false → ReadP o "is_local" w s y fun v s => Truth v w s y fun b s =>
  (b = true → ReadP o "temp_original" w s y fun v s => (v ≠ .meth (cs "DEFAULT") → PeBack o args w s y) ∧ (¬v ≠ .meth (cs "DEFAULT") → PeDrop c o args w s y)) ∧ (¬b = true → PeDrop c o args w s y))
theorem peExit_iff {c o a w s y} : PeExitAt c o a w s y ↔ y = peExit c o a w s := by
  unfold PeExitAt peExit; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => if_iff peBack_iff peDrop_iff) peDrop_iff)

/-! ### __enter__ (:1486-1642) -/
/-- `for patching in self.additional_patchers`, with the dict extra_args -/
def enterMore (o : V) : List V → Names → M V
  | [], r => newM 0 (dictV r)
  | p :: l, r => do let a ← meth (← readP o "_exit_stack") "enter_context" [p]; if (← readP p "new") = defaultV then do enterMore o l (← updated r a) else enterMore o l r
def EnterMore (o : V) (w : World) (y : R V) : List V → Names → S → Prop
  | [], r, s => y = (.ok (newV s 0 (dictV r)), s)
  | p :: l, r, s => ReadP o "_exit_stack" w s y fun x s => Meth x "enter_context" [p] w s y fun a s => ReadP p "new" w s y fun n s => (n = .meth (cs "DEFAULT") → Updated r a s y fun r => EnterMore o w y l r s) ∧ (¬n = .meth (cs "DEFAULT") → EnterMore o w y l r s)
theorem enterMore_iff {o w y} : ∀ {l r s}, EnterMore o w y l r s ↔ y = enterMore o l r w s
  | [], _, _ => Iff.rfl
  | p :: l, _, _ => by unfold EnterMore enterMore; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => meth_iff fun _ _ => readP_iff fun _ _ => if_iff (updated_iff fun _ => enterMore_iff) enterMore_iff
def keyText (v : V) : M T := match v with | .str t => return t | _ => raise badShape
def KeyText (v : V) (s : S) (y : R V) (K : T → Prop) : Prop := (∀ t, v = .str t → K t) ∧ ((∀ t, v ≠ .str t) → y = (.error badShape, s))
theorem keyText_iff {v w s y K} {k : T → S → R V} (h : ∀ t, K t ↔ y = k t s) : KeyText v s y K ↔ y = Then (keyText v w s) k := by
  refine (text_iff (n := v) (b := fun _ => (.error badShape, s)) h Iff.rfl).trans ?_; unfold keyText; cases v <;> rfl
/-- The try statement: what stands in it -/
def peTry (o new : V) : M V := do
  let _ ← call "setattr" [← readP o "target", ← readP o "attribute", new]
  if (← readP o "attribute_name") ≠ .none then do
    if (← readP o "new") = defaultV then do let n ← keyText (← readP o "attribute_name"); enterMore o (← iterM (← readP o "additional_patchers")) [(n, new)]
    else do enterMore o (← iterM (← readP o "additional_patchers")) []
  else return new
def PeTry (o new : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "target" w s y fun t s => ReadP o "attribute" w s y fun a s => On (w.ask "setattr" [t, a, new] s) y fun _ s => ReadP o "attribute_name" w s y fun n s =>
  (n ≠ .none → ReadP o "new" w s y fun v s => (v = .meth (cs "DEFAULT") → ReadP o "attribute_name" w s y fun n s => KeyText n s y fun n => ReadP o "additional_patchers" w s y fun l s => Iter l w s y fun l s => EnterMore o w y l [(n, new)] s) ∧
    (¬v = .meth (cs "DEFAULT") → ReadP o "additional_patchers" w s y fun l s => Iter l w s y fun l s => EnterMore o w y l [] s)) ∧ (¬n ≠ .none → y = (.ok new, s))
theorem peTry_iff {o n w s y} : PeTry o n w s y ↔ y = peTry o n w s := by
  unfold PeTry peTry; simp only [bind_run, ite_run, pure_run]
  exact readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => if_iff (readP_iff fun _ _ => if_iff (readP_iff fun _ _ => keyText_iff fun _ => readP_iff fun _ _ => iter_iff fun _ _ => enterMore_iff) (readP_iff fun _ _ => iter_iff fun _ _ => enterMore_iff)) Iff.rfl
/-- What is behind the choice of new: the state that __exit__ needs, and the patch. -/
def peSet (o original loc new : V) : M V := do
  let _ ← setV o "temp_original" original; let _ ← setV o "is_local" loc; let _ ← setV o "_exit_stack" (← call "contextlib.ExitStack"); let _ ← setV o "is_started" (.bool true)
  fun w s => match peTry o new w s with
    | (.error e, s) => (do if (← truthM (← meth o "__exit__" (excArgs e))) = false then raise e else return .none : M V) w s
    | (.ok v, s) => (.ok v, s)
def PeSet (o original loc new : V) (w : World) (s : S) (y : R V) : Prop := Put o "temp_original" original w s y fun s => Put o "is_local" loc w s y fun s => On (w.ask "contextlib.ExitStack" [] s) y fun x s => Put o "_exit_stack" x w s y fun s => Put o "is_started" (.bool true) w s y fun s =>
  ∀ r, PeTry o new w s r → (∀ e s, r = (.error e, s) → Meth o "__exit__" [.meth (e.mro.headD []), excObj e, .meth (cs "traceback")] w s y fun v s => Truth v w s y fun b s => (b = false → y = (.error e, s)) ∧ (¬b = false → y = (.ok .none, s))) ∧ ∀ v s, r = (.ok v, s) → y = (.ok v, s)
theorem peSet_iff {o a b n w s y} : PeSet o a b n w s y ↔ y = peSet o a b n w s := by
  unfold PeSet peSet; simp only [bind_run]
  refine put_iff fun _ _ => put_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => put_iff fun _ s => ?_
  rw [one_iff fun _ => peTry_iff]
  rcases peTry o n w s with ⟨e | v, s⟩
  · rw [ends_error]; simp only [ite_run]; exact meth_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl
  · rw [ends_ok]
/-- A call of a class without arguments by place: AsyncMock, MagicMock and NonCallableMagicMock are asked by their names. -/
def callK (k : V) (kw : Names) : M V := match k with | .meth n => fun w s => w.call ⟨n, [], kw⟩ s | k => callV k [] kw
def CalledK (k : V) (kw : Names) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := (∀ n, k = .meth n → On (w.call ⟨n, [], kw⟩ s) y K) ∧ ((∀ n, k ≠ .meth n) → Called k [] kw w s y K)
theorem calledK_iff {k kw w s y K} {l : V → S → R V} (h : ∀ v s, K v s ↔ y = l v s) : CalledK k kw w s y K ↔ y = Then (callK k kw w s) l := by
  unfold CalledK callK; cases k with
  | meth n => exact Iff.trans ⟨fun g => g.1 n rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => absurd rfl (q n)⟩⟩ (on_iff h)
  | _ => exact Iff.trans ⟨fun g => g.2 fun _ q => (by cases q), fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩ (called_iff h)
/-- spec and spec_set for the new mock (:1518-1530): True stands for the object that is replaced. -/
def specsOf (spec ss original : V) : V × V :=
  if spec = .bool true then (if ss = .bool true then (.none, original) else (original, ss))
  else if spec ≠ .none then (if ss = .bool true then (.none, spec) else (spec, ss)) else if ss = .bool true then (.none, original) else (.none, ss)
def SpecsOf (spec ss original : V) (a b : V) : Prop :=
  (spec = .bool true → (ss = .bool true → a = .none ∧ b = original) ∧ (¬ss = .bool true → a = original ∧ b = ss)) ∧
  (¬spec = .bool true → spec ≠ .none → (ss = .bool true → a = .none ∧ b = spec) ∧ (¬ss = .bool true → a = spec ∧ b = ss)) ∧
  (spec = .none → a = .none ∧ (ss = .bool true → b = original) ∧ (¬ss = .bool true → b = ss))
theorem specsOf_iff {x y o a b} : SpecsOf x y o a b ↔ (a, b) = specsOf x y o := by
  unfold SpecsOf specsOf
  by_cases h : x = .bool true
  · subst h; by_cases g : y = .bool true <;> simp [g]
  · by_cases k : x = .none
    · subst k; by_cases g : y = .bool true <;> simp [g]
    · by_cases g : y = .bool true <;> simp [h, k, g]
/-- `spec if spec_set is None else spec_set` -/
def thisSpec (spec ss : V) : V := if ss ≠ .none then ss else spec
def ThisSpec (spec ss this : V) : Prop := (ss ≠ .none → this = ss) ∧ (¬ss ≠ .none → this = spec)
theorem thisSpec_iff {a b v : V} : ThisSpec a b v ↔ v = thisSpec a b := by unfold ThisSpec thisSpec; by_cases h : b = .none <;> simp [h]
/-- The class for a spec: AsyncMock for a coroutine function, else by whether it can be called; a list of names can if `__call__` is in it. -/
def bySpec (spec ss : V) : M V := do
  if spec ≠ .none ∨ ss ≠ .none then do
    let this := thisSpec spec ss
    if (← isA "_is_list" [this]) = true then pick this (← inM (st "__call__") this) else pick this (← isA "callable" [this])
  else return cls "MagicMock"
where pick (this : V) (can : Bool) : M V := do if (← isA "_is_async_obj" [this]) = true then return cls "AsyncMock" else if can = false then return cls "NonCallableMagicMock" else return cls "MagicMock"
def BySpec (spec ss : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop :=
  ((spec ≠ .none ∨ ss ≠ .none) → ∀ this, ThisSpec spec ss this →
    let Pick : Bool → S → Prop := fun can s => IsA "_is_async_obj" [this] w s y fun b s => (b = true → K (.meth (cs "AsyncMock")) s) ∧ (¬b = true → (can = false → K (.meth (cs "NonCallableMagicMock")) s) ∧ (¬can = false → K (.meth (cs "MagicMock")) s))
    IsA "_is_list" [this] w s y fun b s => (b = true → InAt (.str (cs "__call__")) this w s y Pick) ∧ (¬b = true → IsA "callable" [this] w s y Pick)) ∧
  (¬(spec ≠ .none ∨ ss ≠ .none) → K (.meth (cs "MagicMock")) s)
theorem bySpec_iff {a b w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : BySpec a b w s y K ↔ y = Then (bySpec a b w s) k := by
  have pick : ∀ {t : V} {can : Bool} {s}, (IsA "_is_async_obj" [t] w s y fun b s => (b = true → K (.meth (cs "AsyncMock")) s) ∧ (¬b = true → (can = false → K (.meth (cs "NonCallableMagicMock")) s) ∧ (¬can = false → K (.meth (cs "MagicMock")) s))) ↔ y = Then (bySpec.pick t can w s) k := by
    intro t can s; unfold bySpec.pick; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
    exact isA_iff fun _ s => if_iff (h _ _) (if_iff (h _ _) (h _ _))
  unfold BySpec bySpec; dsimp only; rw [one_iff fun _ => thisSpec_iff]
  simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact if_iff (isA_iff fun _ _ => if_iff (in_iff fun _ _ => pick) (isA_iff fun _ _ => pick)) (h _ _)
/-- The class of the new mock (:1538-1561) -/
def klassOf (callable spec ss original : V) : M V := do
  if callable ≠ .none then return callable
  else if spec = .none then do if (← isA "_is_async_obj" [original]) = true then return cls "AsyncMock" else bySpec spec ss
  else bySpec spec ss
def KlassOf (callable spec ss original : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := (callable ≠ .none → K callable s) ∧
  (¬callable ≠ .none → (spec = .none → IsA "_is_async_obj" [original] w s y fun b s => (b = true → K (.meth (cs "AsyncMock")) s) ∧ (¬b = true → BySpec spec ss w s y K)) ∧ (¬spec = .none → BySpec spec ss w s y K))
theorem klassOf_iff {c a b o w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : KlassOf c a b o w s y K ↔ y = Then (klassOf c a b o w s) k := by
  unfold KlassOf klassOf; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact if_iff (h _ _) (if_iff (isA_iff fun _ _ => if_iff (h _ _) (bySpec_iff h)) (bySpec_iff h))
/-- self.kwargs, which is a dict with texts as keys -/
def kwOf (v : V) : M Names := match namesOf v with | some l => return l | none => raise badShape
def KwOf (v : V) (s : S) (y : R V) (K : Names → Prop) : Prop := (∀ l, namesOf v = some l → K l) ∧ (namesOf v = none → y = (.error badShape, s))
theorem kwOf_iff {v w s y K} {k : Names → S → R V} (h : ∀ l, K l ↔ y = k l s) : KwOf v s y K ↔ y = Then (kwOf v w s) k := by
  unfold KwOf kwOf; rw [opt_iff]; cases namesOf v with
  | none => exact Iff.rfl
  | some l => exact h l
/-- spec and spec_set as keyword arguments, where they are not None -/
def specKw (spec ss : V) : Names := (if spec ≠ .none then [(cs "spec", spec)] else []) ++ (if ss ≠ .none then [(cs "spec_set", ss)] else [])
def SpecKw (spec ss : V) (l : Names) : Prop := ∃ a b, l = a ++ b ∧ (spec ≠ .none → a = [(cs "spec", spec)]) ∧ (¬spec ≠ .none → a = []) ∧ (ss ≠ .none → b = [(cs "spec_set", ss)]) ∧ (¬ss ≠ .none → b = [])
theorem specKw_iff {a b l} : SpecKw a b l ↔ l = specKw a b := by
  unfold SpecKw specKw
  by_cases h : a = .none <;> by_cases g : b = .none <;> simp [h, g]
/-- Does the mock get the name of the attribute? -/
def getsName (o k : V) : M Bool := do
  if (← isA "isinstance" [k, cls "type"]) = true then do if (← isA "issubclass" [k, cls "NonCallableMock"]) = true then truthM (← readP o "attribute") else return false
  else return false
def GetsName (o k : V) (w : World) (s : S) (y : R V) (K : Bool → S → Prop) : Prop := IsA "isinstance" [k, .meth (cs "type")] w s y fun b s => (b = true → IsA "issubclass" [k, .meth (cs "NonCallableMock")] w s y fun b s =>
  (b = true → ReadP o "attribute" w s y fun a s => Truth a w s y K) ∧ (¬b = true → K false s)) ∧ (¬b = true → K false s)
theorem getsName_iff {o c w s y K} {k : Bool → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : GetsName o c w s y K ↔ y = Then (getsName o c w s) k := by
  unfold GetsName getsName; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact isA_iff fun _ _ => if_iff (isA_iff fun _ _ => if_iff (readP_iff fun _ _ => truth_iff h) (h _ _)) (h _ _)
def noNameX : X := builtinX "KeyError" ["LookupError"] (cs "'name'")
/-- The mock of an instance, as the return value of the mock of the class new (:1574-1586) -/
def peInstance (new k spec ss : V) (kw : Names) : M V := do
  let this := thisSpec spec ss
  let go (k : V) : M V :=
    if kw.any (fun p => decide (p.1 = cs "name")) = true then
      if kw.any (fun p => decide (p.1 = cs "_new_parent" ∨ p.1 = cs "_new_name")) = true then raise badShape
      else do let r ← callK k ([(cs "_new_parent", new), (cs "_new_name", st "()")] ++ kw.filter fun p => p.1 ≠ cs "name"); setV new "return_value" r
    else raise noNameX
  if (← isA "_is_list" [this]) = false then do if (← isA "_instance_callable" [this]) = false then go (cls "NonCallableMagicMock") else go k
  else go k
def PeInstance (new k spec ss : V) (kw : Names) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := ∀ this, ThisSpec spec ss this →
  let Go : V → S → Prop := fun k s => (kw.any (fun p => decide (p.1 = cs "name")) = true → (kw.any (fun p => decide (p.1 = cs "_new_parent" ∨ p.1 = cs "_new_name")) = true → y = (.error badShape, s)) ∧
      (¬kw.any (fun p => decide (p.1 = cs "_new_parent" ∨ p.1 = cs "_new_name")) = true → CalledK k ([(cs "_new_parent", new), (cs "_new_name", .str (cs "()"))] ++ kw.filter fun p => p.1 ≠ cs "name") w s y fun r s => Put new "return_value" r w s y K)) ∧
    (¬kw.any (fun p => decide (p.1 = cs "name")) = true → y = (.error (builtinX "KeyError" ["LookupError"] (cs "'name'")), s))
  IsA "_is_list" [this] w s y fun b s => (b = false → IsA "_instance_callable" [this] w s y fun b s => (b = false → Go (.meth (cs "NonCallableMagicMock")) s) ∧ (¬b = false → Go k s)) ∧ (¬b = false → Go k s)
theorem peInstance_iff {n c a b kw w s y K} {k : V → S → R V} (h : ∀ v s, K s ↔ y = k v s) : PeInstance n c a b kw w s y K ↔ y = Then (peInstance n c a b kw w s) k := by
  unfold PeInstance peInstance; rw [one_iff fun _ => thisSpec_iff]
  simp only [bind_run, ite_run, then_then, then_ite, raise_run]
  exact isA_iff fun _ _ => if_iff (isA_iff fun _ _ => if_iff (if_iff (if_iff Iff.rfl (calledK_iff fun _ _ => put_iff h)) Iff.rfl) (if_iff (if_iff Iff.rfl (calledK_iff fun _ _ => put_iff h)) Iff.rfl)) (if_iff (if_iff Iff.rfl (calledK_iff fun _ _ => put_iff h)) Iff.rfl)
/-- The call of the class k: mine are the keyword arguments of the function itself, over which those of the patch go. -/
def peCall (k spec ss kwargs : V) (inherit : Bool) (mine : Names) : M V := do
  let l ← kwOf kwargs
  let new ← callK k (l.foldl (fun l p => putName p.1 p.2 l) mine)
  if inherit = true then do if (← isA "_is_instance_mock" [new]) = true then do let _ ← peInstance new k spec ss (l.foldl (fun l p => putName p.1 p.2 l) mine); return new else return new
  else return new
def PeCall (k spec ss kwargs : V) (inherit : Bool) (mine : Names) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := KwOf kwargs s y fun l => CalledK k (l.foldl (fun l p => putName p.1 p.2 l) mine) w s y fun new s =>
  (inherit = true → IsA "_is_instance_mock" [new] w s y fun b s => (b = true → PeInstance new k spec ss (l.foldl (fun l p => putName p.1 p.2 l) mine) w s y (K new)) ∧ (¬b = true → K new s)) ∧ (¬inherit = true → K new s)
theorem peCall_iff {c a b d i m w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : PeCall c a b d i m w s y K ↔ y = Then (peCall c a b d i m w s) k := by
  unfold PeCall peCall; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact kwOf_iff fun l => calledK_iff fun n _ => if_iff (isA_iff fun _ _ => if_iff (peInstance_iff (k := fun _ s => k n s) fun _ _ => h _ _) (h _ _)) (h _ _)
def peGo (o callable kwargs original spec ss : V) (inherit : Bool) : M V := do
  let k ← klassOf callable spec ss original
  if (← getsName o k) = true then do let a ← readP o "attribute"; peCall k spec ss kwargs inherit (specKw spec ss ++ [(cs "name", a)]) else peCall k spec ss kwargs inherit (specKw spec ss)
def PeGo (o callable kwargs original spec ss : V) (inherit : Bool) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := ∀ own, SpecKw spec ss own → KlassOf callable spec ss original w s y fun k s =>
  GetsName o k w s y fun b s => (b = true → ReadP o "attribute" w s y fun a s => PeCall k spec ss kwargs inherit (own ++ [(cs "name", a)]) w s y K) ∧ (¬b = true → PeCall k spec ss kwargs inherit own w s y K)
theorem peGo_iff {o c d e a b i w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : PeGo o c d e a b i w s y K ↔ y = Then (peGo o c d e a b i w s) k := by
  unfold PeGo peGo; rw [one_iff fun _ => specKw_iff]; simp only [bind_run, ite_run, then_then, then_ite]
  exact klassOf_iff fun _ _ => getsName_iff fun _ _ => if_iff (readP_iff fun _ _ => peCall_iff h) (peCall_iff h)
/-- `new is DEFAULT and autospec is None`: a mock is made (:1516-1586). The answer is new. -/
def peMake (o spec ss callable kwargs original : V) : M V := do
  let r := specsOf spec ss original
  if r.1 ≠ .none ∨ r.2 ≠ .none then
    if original = defaultV then raise (typeX (cs "Can't use 'spec' with create=True")) else do peGo o callable kwargs original r.1 r.2 (← isA "isinstance" [original, cls "type"])
  else peGo o callable kwargs original r.1 r.2 false
def PeMake (o spec ss callable kwargs original : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := ∀ r : V × V, SpecsOf spec ss original r.1 r.2 →
  ((r.1 ≠ .none ∨ r.2 ≠ .none) → (original = .meth (cs "DEFAULT") → y = (.error (builtinX "TypeError" [] (cs "Can't use 'spec' with create=True")), s)) ∧
    (¬original = .meth (cs "DEFAULT") → IsA "isinstance" [original, .meth (cs "type")] w s y fun b s => PeGo o callable kwargs original r.1 r.2 b w s y K)) ∧
  (¬(r.1 ≠ .none ∨ r.2 ≠ .none) → PeGo o callable kwargs original r.1 r.2 false w s y K)
theorem peMake_iff {o a b c d e w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : PeMake o a b c d e w s y K ↔ y = Then (peMake o a b c d e w s) k := by
  unfold PeMake peMake; rw [one_iff (c := specsOf a b e) fun r => (specsOf_iff (a := r.1) (b := r.2))]
  simp only [bind_run, ite_run, then_then, then_ite, raise_run]
  exact if_iff (if_iff Iff.rfl (isA_iff fun _ _ => peGo_iff h)) (peGo_iff h)
/-- `autospec is not None`: create_autospec makes the mock (:1587-1615). -/
def peAuto (o new ss auto kwargs original : V) : M V := do
  if new ≠ defaultV then raise (typeX (cs "autospec creates the mock for you. Can't specify autospec and new."))
  else if original = defaultV then raise (typeX (cs "Can't use 'autospec' with create=True"))
  else do
    let ss ← truthM ss
    let auto := if auto = .bool true then original else auto
    if (← isA "_is_instance_mock" [← readP o "target"]) = true then do
      let a ← reprM (← readP o "attribute"); let t ← reprM (← readP o "target"); let v ← reprM auto
      raise (specX (cs "Cannot autospec attr " ++ (a ++ (cs " as the patch target has already been mocked out. [target=" ++ (t ++ (cs ", attr=" ++ (v ++ cs "]")))))))
    else if (← isA "_is_instance_mock" [auto]) = true then do
      let x ← readP o "target"; let d ← readP o "target"; let n ← getOr x "__name__" d
      let a ← reprM (← readP o "attribute"); let n ← reprM n; let t ← reprM (← readP o "target"); let v ← reprM auto
      raise (specX (cs "Cannot autospec attr " ++ (a ++ (cs " from target " ++ (n ++ (cs " as it has already been mocked out. [target=" ++ (t ++ (cs ", attr=" ++ (v ++ cs "]")))))))))
    else do
      let a ← readP o "attribute"
      let l ← kwOf kwargs
      match l.find? (fun p => decide (p.1 = cs "spec_set" ∨ p.1 = cs "_name")) with
      | some p => raise (typeX (cs "unittest.mock.create_autospec() got multiple values for keyword argument '" ++ (p.1 ++ cs "'")))
      | none => call "create_autospec" [auto] ([(cs "spec_set", .bool ss), (cs "_name", a)] ++ l)
def PeAuto (o new ss auto kwargs original : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop :=
  (new ≠ .meth (cs "DEFAULT") → y = (.error (builtinX "TypeError" [] (cs "autospec creates the mock for you. Can't specify autospec and new.")), s)) ∧ (¬new ≠ .meth (cs "DEFAULT") →
  (original = .meth (cs "DEFAULT") → y = (.error (builtinX "TypeError" [] (cs "Can't use 'autospec' with create=True")), s)) ∧ (¬original = .meth (cs "DEFAULT") →
  Truth ss w s y fun ss s => ∀ spec, spec = (if auto = .bool true then original else auto) → ReadP o "target" w s y fun t s => IsA "_is_instance_mock" [t] w s y fun b s =>
    (b = true → ReadP o "attribute" w s y fun a s => Repr a w s y fun a s => ReadP o "target" w s y fun t s => Repr t w s y fun t s => Repr spec w s y fun v s =>
      y = (.error (specX (cs "Cannot autospec attr " ++ (a ++ (cs " as the patch target has already been mocked out. [target=" ++ (t ++ (cs ", attr=" ++ (v ++ cs "]"))))))), s)) ∧
    (¬b = true → IsA "_is_instance_mock" [spec] w s y fun b s =>
      (b = true → ReadP o "target" w s y fun x s => ReadP o "target" w s y fun d s => GetOr x "__name__" d w s y fun n s => ReadP o "attribute" w s y fun a s => Repr a w s y fun a s => Repr n w s y fun n s => ReadP o "target" w s y fun t s => Repr t w s y fun t s => Repr spec w s y fun v s =>
        y = (.error (specX (cs "Cannot autospec attr " ++ (a ++ (cs " from target " ++ (n ++ (cs " as it has already been mocked out. [target=" ++ (t ++ (cs ", attr=" ++ (v ++ cs "]"))))))))), s)) ∧
      (¬b = true → ReadP o "attribute" w s y fun a s => KwOf kwargs s y fun l =>
        (∀ p, l.find? (fun p => decide (p.1 = cs "spec_set" ∨ p.1 = cs "_name")) = some p → y = (.error (builtinX "TypeError" [] (cs "unittest.mock.create_autospec() got multiple values for keyword argument '" ++ (p.1 ++ cs "'"))), s)) ∧
        (l.find? (fun p => decide (p.1 = cs "spec_set" ∨ p.1 = cs "_name")) = none → On (w.ask "create_autospec" [spec] s ([(cs "spec_set", .bool ss), (cs "_name", a)] ++ l)) y K)))))
theorem peAuto_iff {o a b c d e w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : PeAuto o a b c d e w s y K ↔ y = Then (peAuto o a b c d e w s) k := by
  unfold PeAuto peAuto; simp only [bind_run, ite_run, then_then, then_ite, raise_run, one_iff fun _ => Iff.rfl]
  refine if_iff Iff.rfl (if_iff Iff.rfl (truth_iff fun ss _ => ?_))
  refine readP_iff fun _ _ => isA_iff fun _ _ => if_iff (readP_iff fun _ _ => repr_iff fun _ _ => readP_iff fun _ _ => repr_iff fun _ _ => repr_iff fun _ _ => Iff.rfl)
    (isA_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => getOr_iff fun _ _ => readP_iff fun _ _ => repr_iff fun _ _ => repr_iff fun _ _ => readP_iff fun _ _ => repr_iff fun _ _ => repr_iff fun _ _ => Iff.rfl)
      (readP_iff fun _ _ => kwOf_iff fun l => ?_))
  rw [opt_iff]; cases l.find? (fun p => decide (p.1 = cs "spec_set" ∨ p.1 = cs "_name")) with
  | none => exact on_iff h
  | some p => exact Iff.rfl
/-- What the function takes for new, and the exceptions before it (:1495-1619) -/
def noFalse (v : V) : V := if v = .bool false then .none else v
/-- `v in (True, None)` -/
def trueOrNone (v : V) : M Bool := do if (← truthM (← eqM v (.bool true))) = true then return true else truthM (← eqM v .none)
def TrueOrNone (v : V) (w : World) (s : S) (y : R V) (K : Bool → S → Prop) : Prop := Compared v (.bool true) w s y fun r s => Truth r w s y fun b s => (b = true → K true s) ∧ (¬b = true → Compared v .none w s y fun r s => Truth r w s y K)
theorem trueOrNone_iff {v w s y K} {k : Bool → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : TrueOrNone v w s y K ↔ y = Then (trueOrNone v w s) k := by
  unfold TrueOrNone trueOrNone; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact compared_iff fun _ _ => truth_iff fun _ _ => if_iff (h _ _) (compared_iff fun _ _ => truth_iff h)
def peNew (o new spec ss auto kwargs callable original : V) : M V := do
  if new = defaultV ∧ auto = .none then peMake o spec ss callable kwargs original
  else if auto ≠ .none then peAuto o new ss auto kwargs original
  else if (← truthM kwargs) = true then raise (typeX (cs "Can't pass kwargs to a mock we aren't creating")) else return new
def PeNew (o new spec ss auto kwargs callable original : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := (new = .meth (cs "DEFAULT") ∧ auto = .none → PeMake o spec ss callable kwargs original w s y K) ∧
  (¬(new = .meth (cs "DEFAULT") ∧ auto = .none) → (auto ≠ .none → PeAuto o new ss auto kwargs original w s y K) ∧
    (¬auto ≠ .none → Truth kwargs w s y fun b s => (b = true → y = (.error (builtinX "TypeError" [] (cs "Can't pass kwargs to a mock we aren't creating")), s)) ∧ (¬b = true → K new s)))
theorem peNew_iff {o a b c d e f g w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : PeNew o a b c d e f g w s y K ↔ y = Then (peNew o a b c d e f g w s) k := by
  unfold PeNew peNew; simp only [bind_run, ite_run, then_then, then_ite, raise_run, pure_run, then_ok]
  exact if_iff (peMake_iff h) (if_iff (peAuto_iff h) (truth_iff fun _ _ => if_iff Iff.rfl (h _ _)))
/-- From get_original to the end: spec, ss and auto are not False. A lazy import is resolved when it is itself the spec. -/
def peFrom (o new spec ss auto kwargs callable : V) : M V := do
  let p ← unpackTwo (← meth o "get_original")
  let go (original : V) : M V := do peSet o original p.2 (← peNew o new spec ss auto kwargs callable original)
  if (← isA "isinstance" [p.1, cls "LazyImportType"]) = true then
    if spec = .bool true ∨ ss = .bool true ∨ auto = .bool true then do go (← meth p.1 "resolve") else go p.1
  else go p.1
def PeFrom (o new spec ss auto kwargs callable : V) (w : World) (s : S) (y : R V) : Prop := Meth o "get_original" [] w s y fun p s => UnpackTwo p w s y fun a loc s =>
  let Go : V → S → Prop := fun original s => PeNew o new spec ss auto kwargs callable original w s y fun new s => PeSet o original loc new w s y
  IsA "isinstance" [a, .meth (cs "LazyImportType")] w s y fun b s => (b = true → ((spec = .bool true ∨ ss = .bool true ∨ auto = .bool true) → Meth a "resolve" [] w s y Go) ∧ (¬(spec = .bool true ∨ ss = .bool true ∨ auto = .bool true) → Go a s)) ∧ (¬b = true → Go a s)
theorem peFrom_iff {o a b c d e f w s y} : PeFrom o a b c d e f w s y ↔ y = peFrom o a b c d e f w s := by
  unfold PeFrom peFrom; simp only [bind_run, ite_run]
  exact meth_iff fun _ _ => unpackTwo_iff fun _ _ _ => isA_iff fun _ _ => if_iff (if_iff (meth_iff fun _ _ => peNew_iff fun _ _ => peSet_iff) (peNew_iff fun _ _ => peSet_iff)) (peNew_iff fun _ _ => peSet_iff)
def startedX : X := builtinX "RuntimeError" [] (cs "Patch is already started")
def peEnter (o : V) : M V := do
  if (← truthM (← readP o "is_started")) = true then raise startedX
  else do
    let new ← readP o "new"; let spec ← readP o "spec"; let ss ← readP o "spec_set"; let auto ← readP o "autospec"; let kwargs ← readP o "kwargs"; let callable ← readP o "new_callable"
    let _ ← setV o "target" (← meth o "getter")
    let spec := noFalse spec; let ss := noFalse ss; let auto := noFalse auto
    if spec ≠ .none ∧ auto ≠ .none then raise (typeX (cs "Can't specify spec and autospec"))
    else if spec ≠ .none ∨ auto ≠ .none then do
      if (← trueOrNone ss) = false then raise (typeX (cs "Can't provide explicit spec_set *and* spec or autospec")) else peFrom o new spec ss auto kwargs callable
    else peFrom o new spec ss auto kwargs callable
/-- v is a, but None when a is False. -/
def NoFalse (a v : V) : Prop := (a = .bool false → v = .none) ∧ (¬a = .bool false → v = a)
theorem noFalse_iff {a v} : NoFalse a v ↔ v = noFalse a := by unfold NoFalse noFalse; by_cases h : a = .bool false <;> simp [h]
def PeEnterAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "is_started" w s y fun b s => Truth b w s y fun b s => (b = true → y = (.error (builtinX "RuntimeError" [] (cs "Patch is already started")), s)) ∧ (¬b = true →
  ReadP o "new" w s y fun new s => ReadP o "spec" w s y fun spec s => ReadP o "spec_set" w s y fun ss s => ReadP o "autospec" w s y fun auto s => ReadP o "kwargs" w s y fun kwargs s => ReadP o "new_callable" w s y fun callable s => Meth o "getter" [] w s y fun t s => Put o "target" t w s y fun s =>
  ∀ spec', NoFalse spec spec' → ∀ ss', NoFalse ss ss' → ∀ auto', NoFalse auto auto' → (spec' ≠ .none ∧ auto' ≠ .none → y = (.error (builtinX "TypeError" [] (cs "Can't specify spec and autospec")), s)) ∧ (¬(spec' ≠ .none ∧ auto' ≠ .none) →
    (spec' ≠ .none ∨ auto' ≠ .none → TrueOrNone ss' w s y fun b s => (b = false → y = (.error (builtinX "TypeError" [] (cs "Can't provide explicit spec_set *and* spec or autospec")), s)) ∧ (¬b = false → PeFrom o new spec' ss' auto' kwargs callable w s y)) ∧
    (¬(spec' ≠ .none ∨ auto' ≠ .none) → PeFrom o new spec' ss' auto' kwargs callable w s y)))
theorem peEnter_iff {o w s y} : PeEnterAt o w s y ↔ y = peEnter o w s := by
  unfold PeEnterAt peEnter; simp only [bind_run, ite_run, raise_run]
  refine readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => put_iff fun _ _ => ?_)
  repeat rw [one_iff fun _ => noFalse_iff]
  exact if_iff Iff.rfl (if_iff (trueOrNone_iff fun _ _ => if_iff Iff.rfl peFrom_iff) peFrom_iff)
/-! ### start, stop (:1669-1684) -/
def paStart (o : V) : M V := do let r ← meth o "__enter__"; let _ ← meth (← readP o "_active_patches") "append" [o]; return r
def PaStartAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "__enter__" [] w s y fun r s => ReadP o "_active_patches" w s y fun l s => Meth l "append" [o] w s y fun _ s => y = (.ok r, s)
theorem paStart_iff {o w s y} : PaStartAt o w s y ↔ y = paStart o w s := by unfold PaStartAt paStart; simp only [bind_run]; exact meth_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
def paStop (o : V) : M V := fun w s => Else ((do meth (← readP o "_active_patches") "remove" [o] : M V) w s) ["ValueError"] (fun _ s => (.ok .none, s)) fun _ s => meth o "__exit__" [.none, .none, .none] w s
def PaStopAt (o : V) (w : World) (s : S) (y : R V) : Prop := ∀ r : R V, ReadP o "_active_patches" w s r (fun l s => Meth l "remove" [o] w s r fun v s => r = (.ok v, s)) → Or r ["ValueError"] y (fun _ s => y = (.ok .none, s)) fun _ s => Meth o "__exit__" [.none, .none, .none] w s y fun v s => y = (.ok v, s)
theorem paStop_iff {o w s y} : PaStopAt o w s y ↔ y = paStop o w s := by
  unfold PaStopAt paStop
  have q : ∀ r : R V, ReadP o "_active_patches" w s r (fun l s => Meth l "remove" [o] w s r fun v s => r = (.ok v, s)) ↔ r = (do meth (← readP o "_active_patches") "remove" [o] : M V) w s := fun r => by rw [bind_run]; exact readP_iff fun _ _ => meth_last
  rw [one_iff q]; exact or_iff (fun _ _ => Iff.rfl) fun _ _ => meth_last
end PyLean.TextLibs.Pdb.Out.Dt.Ut
