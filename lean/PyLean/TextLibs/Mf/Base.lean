import PyLean.TextLibs.Wh.Start3

/-! Lib/modulefinder.py: the two maps, Module, the setting up and the messages of ModuleFinder, and the functions that find a module by its name, with their laws. self, a module and the dicts of self are objects of the outside. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf

open PyLean PyLean.CoreLibs.Cli PyLean.Binary64
open PyLean.TextLibs.Bd (T)

/-! ### AddPackagePath, ReplacePackage (:29-42) -/
/-- a is packagename and path. -/
def addPackagePath (a : V × V) : M V := do let l ← listFor (cls "packagePathMap") a.1; let _ ← meth l "append" [a.2]; return .none
def AddPackagePathAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ListFor (.meth (cs "packagePathMap")) a.1 w s y fun l s => Meth l "append" [a.2] w s y fun _ s => y = (.ok .none, s)
theorem addPackagePath_iff {a w s y} : AddPackagePathAt a w s y ↔ y = addPackagePath a w s := by unfold AddPackagePathAt addPackagePath; simp only [bind_run]; exact listFor_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
/-- a is oldname and newname. -/
def replacePackage (a : V × V) : M V := do let _ ← call "[]=" [cls "replacePackageMap", a.1, a.2]; return .none
def ReplacePackageAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "[]=" [.meth (cs "replacePackageMap"), a.1, a.2] s) y fun _ s => y = (.ok .none, s)
theorem replacePackage_iff {a w s y} : ReplacePackageAt a w s y ↔ y = replacePackage a w s := by unfold ReplacePackageAt replacePackage; simp only [bind_run]; exact on_iff fun _ _ => Iff.rfl

/-! ### Module (:100-122) -/
/-- An empty dict -/
def noItems : V := .dict .nil
/-- a is self, name, file and path. -/
def moduleInit (a : V × V × Option V × Option V) : M V := do
  let _ ← setV a.1 "__name__" a.2.1; let _ ← setV a.1 "__file__" (dflt a.2.2.1 .none); let _ ← setV a.1 "__path__" (dflt a.2.2.2 .none); let _ ← setV a.1 "__code__" .none
  let _ ← setV a.1 "globalnames" (← newM 0 noItems); let _ ← setV a.1 "starimports" (← newM 0 noItems); return .none
def ModuleInitAt (a : V × V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f p, Arg a.2.2.1 .none f → Arg a.2.2.2 .none p → Put a.1 "__name__" a.2.1 w s y fun s => Put a.1 "__file__" f w s y fun s => Put a.1 "__path__" p w s y fun s =>
  Put a.1 "__code__" .none w s y fun s => Put a.1 "globalnames" (newV s 0 (.dict .nil)) w s y fun s => Put a.1 "starimports" (newV s 0 (.dict .nil)) w s y fun s => y = (.ok .none, s)
theorem moduleInit_iff {a w s y} : ModuleInitAt a w s y ↔ y = moduleInit a w s := by
  unfold ModuleInitAt moduleInit
  refine Iff.trans ⟨fun h => h _ _ (arg_iff.2 rfl) (arg_iff.2 rfl), fun h f p hf hp => by rw [arg_iff.1 hf, arg_iff.1 hp]; exact h⟩ ?_
  simp only [bind_run, newM_run, then_ok]
  exact put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => Iff.rfl
/-- `if self.n is not None: s = s + ", %r" % (self.n,)` -/
def partOf (o : V) (n : String) (t : T) : M T := do if (← readP o n) = .none then return t else do let r ← repA (← readP o n); return t ++ (cs ", " ++ r)
def PartOf {β : Type} (o : V) (n : String) (t : T) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := ReadP o n w s y fun v s => (v = .none → K t s) ∧ (¬v = .none → ReadP o n w s y fun v s => RepW w y .whole v s fun r s => K (t ++ (cs ", " ++ r)) s)
theorem partOf_iff {β : Type} {o n t w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PartOf o n t w s y K ↔ y = Then (partOf o n t w s) k := by
  unfold PartOf partOf; simp only [bind_run, ite_run, then_then, then_ite]; exact readP_iff fun _ _ => if_iff (h _ _) (readP_iff fun _ _ => repW_iff fun _ _ => h _ _)
def moduleRepr (o : V) : M V := do let r ← repA (← readP o "__name__"); let t ← partOf o "__file__" (cs "Module(" ++ r); let t ← partOf o "__path__" t; return .str (t ++ cs ")")
def ModuleReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__name__" w s y fun n s => RepW w y .whole n s fun r s => PartOf o "__file__" (cs "Module(" ++ r) w s y fun t s => PartOf o "__path__" t w s y fun t s => y = (.ok (.str (t ++ cs ")")), s)
theorem moduleRepr_iff {o w s y} : ModuleReprAt o w s y ↔ y = moduleRepr o w s := by unfold ModuleReprAt moduleRepr; simp only [bind_run]; exact readP_iff fun _ _ => repW_iff fun _ _ => partOf_iff fun _ _ => partOf_iff fun _ _ => Iff.rfl

/-! ### ModuleFinder.__init__ (:126-136) -/
structure FindArgs where
  path : Option V := none
  debug : Option V := none
  excludes : Option V := none
  replaces : Option V := none
/-- `x if x is not None else []` -/
def orList (x : Option V) : M V := if dflt x .none = .none then newM 0 (V.list []) else return dflt x .none
def OrList (x : Option V) (s : S) (K : V → Prop) : Prop := ∀ v, Arg x .none v → (v = .none → K (newV s 0 (V.list []))) ∧ (¬v = .none → K v)
theorem orList_iff {β : Type} {x} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : OrList x s K ↔ y = Then (orList x w s) k := by
  unfold OrList orList; rw [arg_all, ite_run, then_ite]; exact if_iff (h _) (h _)
def finderInit (a : V × FindArgs) : M V := do
  let p ← (if dflt a.2.path .none = .none then readP sysV "path" else return dflt a.2.path .none); let o := a.1
  let _ ← setV o "path" p; let _ ← setV o "modules" (← newM 0 noItems); let _ ← setV o "badmodules" (← newM 0 noItems); let _ ← setV o "debug" (dflt a.2.debug (.int 0)); let _ ← setV o "indent" (.int 0)
  let _ ← setV o "excludes" (← orList a.2.excludes); let _ ← setV o "replace_paths" (← orList a.2.replaces); let _ ← setV o "processed_paths" (← newM 0 (V.list [])); return .none
def FinderInitAt (a : V × FindArgs) (w : World) (s : S) (y : R V) : Prop := ∀ p d, Arg a.2.path .none p → Arg a.2.debug (.int 0) d →
  let o := a.1
  let Go : V → S → Prop := fun p s => Put o "path" p w s y fun s => Put o "modules" (newV s 0 (.dict .nil)) w s y fun s => Put o "badmodules" (newV s 0 (.dict .nil)) w s y fun s => Put o "debug" d w s y fun s => Put o "indent" (.int 0) w s y fun s =>
    OrList a.2.excludes s fun v => Put o "excludes" v w s y fun s => OrList a.2.replaces s fun v => Put o "replace_paths" v w s y fun s => Put o "processed_paths" (newV s 0 (V.list [])) w s y fun s => y = (.ok .none, s)
  (p = .none → ReadP (.meth (cs "sys")) "path" w s y Go) ∧ (¬p = .none → Go p s)
theorem finderInit_iff {a w s y} : FinderInitAt a w s y ↔ y = finderInit a w s := by
  unfold FinderInitAt finderInit
  refine Iff.trans ⟨fun h => h _ _ (arg_iff.2 rfl) (arg_iff.2 rfl), fun h f p hf hp => by rw [arg_iff.1 hf, arg_iff.1 hp]; exact h⟩ ?_
  simp only [bind_run, ite_run, then_ite, pure_run, newM_run, then_ok]
  refine if_iff (readP_iff fun _ _ => ?_) ?_ <;>
    exact put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => orList_iff fun _ => put_iff fun _ _ => orList_iff fun _ => put_iff fun _ _ => put_iff fun _ _ => Iff.rfl

/-! ### msg, msgin, msgout (:138-157) -/
/-- `a <= b` for numbers, floats and texts; an int and a float are compared exactly. -/
def leV (a b : V) : Option Bool := match numOf a, numOf b with
  | some i, some j => some (decide (i ≤ j))
  | some i, none => (match fltOf b with | some y => float_richcompare y (.int i) .ge | none => none)
  | none, some j => (match fltOf a with | some x => float_richcompare x (.int j) .le | none => none)
  | none, none => match fltOf a, fltOf b with
    | some x, some y => some (F64.le x y)
    | _, _ => match a, b with | .str t, .str u => some (decide (t ≤ u)) | _, _ => none
def LeIs (a b : V) (r : Bool) : Prop := (∃ i j, numOf a = some i ∧ numOf b = some j ∧ (r = true ↔ i ≤ j)) ∨ (∃ x y, fltOf a = some x ∧ fltOf b = some y ∧ F64.le x y = r) ∨ (∃ x j, fltOf a = some x ∧ numOf b = some j ∧ float_richcompare x (.int j) .le = some r) ∨
  (∃ i y, numOf a = some i ∧ fltOf b = some y ∧ float_richcompare y (.int i) .ge = some r) ∨ ∃ t u, a = .str t ∧ b = .str u ∧ (r = true ↔ t ≤ u)
theorem bool_dec {p : Prop} [Decidable p] {r : Bool} : (r = true ↔ p) ↔ some (decide p) = some r := by by_cases h : p <;> cases r <;> simp [h]
theorem num_flt {a : V} {i} (h : numOf a = some i) : fltOf a = none := by cases a <;> first | rfl | cases h
theorem leIs_iff {a b r} : LeIs a b r ↔ leV a b = some r := by
  unfold LeIs leV
  rcases p : numOf a with _ | i <;> rcases q : numOf b with _ | j
  · rcases x : fltOf a with _ | x' <;> rcases z : fltOf b with _ | z' <;> dsimp only
    · cases a <;> cases b <;> simp [bool_dec]
    · cases a <;> cases b <;> simp_all [fltOf]
    · cases a <;> cases b <;> simp_all [fltOf]
    · cases a <;> cases b <;> simp_all [fltOf]
  · have z := num_flt q; rcases x : fltOf a with _ | x' <;> cases b <;> simp_all [numOf]
  · have z := num_flt p; rcases x : fltOf b with _ | x' <;> cases a <;> simp_all [numOf]
  · have x := num_flt p; have z := num_flt q; simp only [x, z]
    refine Iff.trans ⟨fun g => ?_, fun g => .inl ⟨i, j, rfl, rfl, g⟩⟩ bool_dec
    rcases g with ⟨_, _, h, k, g⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩
    · cases h; cases k; exact g
    · cases h
    · cases h
    · cases h
    · subst h; cases p
/-- `a <= b`; two containers of one kind are outside of the law. -/
def leM (a b : V) : M V := if isObj a = true ∨ isObj b = true then call "<=" [a, b] else match leV a b with
  | some r => return .bool r
  | none => if kindName a = kindName b ∧ ¬a = .none then raise badShape else raise (typeX (cs "'<=' not supported between instances of '" ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'")))))
def LeM {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj a = true ∨ isObj b = true → On (w.ask "<=" [a, b] s) y K) ∧ (¬(isObj a = true ∨ isObj b = true) →
  (∀ r, LeIs a b r → K (.bool r) s) ∧ ((¬∃ r, LeIs a b r) → (kindName a = kindName b ∧ ¬a = .none → y = (.error badShape, s)) ∧
    (¬(kindName a = kindName b ∧ ¬a = .none) → y = (.error (typeX (cs "'<=' not supported between instances of '" ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'"))))), s))))
theorem leM_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LeM a b w s y K ↔ y = Then (leM a b w s) k := by
  unfold LeM leM; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  cases q : leV a b with
  | none =>
    refine Iff.trans ⟨fun g => g.2 fun ⟨r, e⟩ => (by rw [leIs_iff, q] at e; cases e), fun g => ⟨fun r e => (by rw [leIs_iff, q] at e; cases e), fun _ => g⟩⟩ ?_
    dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl Iff.rfl
  | some r => exact Iff.trans ⟨fun g => g.1 r (leIs_iff.2 q), fun g => ⟨fun _ e => (by rw [leIs_iff, q] at e; cases e; exact g), fun n => absurd ⟨r, leIs_iff.2 q⟩ n⟩⟩ (h _ _)
/-- `range(v)`: how many numbers it has. An object is outside of the law. -/
def rangeM (v : V) : M Nat := match numOf v with | some i => return i.toNat | none => if isObj v = true then raise badShape else raise (typeX (cs "'" ++ (kindName v ++ cs "' object cannot be interpreted as an integer")))
def RangeM {β : Type} (v : V) (s : S) (y : R β) (K : Nat → Prop) : Prop := (∀ i, numOf v = some i → ∀ n : Nat, (0 ≤ i → (n : Int) = i) → (i < 0 → n = 0) → K n) ∧
  (numOf v = none → (isObj v = true → y = (.error badShape, s)) ∧ (¬isObj v = true → y = (.error (typeX (cs "'" ++ (kindName v ++ cs "' object cannot be interpreted as an integer"))), s)))
theorem rangeM_iff {β : Type} {v} {w : World} {s} {y : R β} {K} {k : Nat → S → R β} (h : ∀ n, K n ↔ y = k n s) : RangeM v s y K ↔ y = Then (rangeM v w s) k := by
  unfold RangeM rangeM; cases numOf v with
  | none => dsimp only; rw [ite_run, then_ite]; exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩ (if_iff Iff.rfl Iff.rfl)
  | some i => refine Iff.trans ⟨fun g => g.1 i rfl i.toNat (fun p => Int.toNat_of_nonneg p) (fun p => by omega), fun g => ⟨fun _ q n p r => ?_, fun q => by cases q⟩⟩ (h _)
              cases q; have : n = i.toNat := by omega
              rw [this]; exact g
/-- `print(v, end=' ')` -/
def out1 (v : V) : M Unit := do let _ ← call "print" [v] [(cs "end", st " ")]; return ()
def Out1 {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := On (w.ask "print" [v] s [(cs "end", .str (cs " "))]) y fun _ s => K s
theorem out1_iff {β : Type} {v w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Out1 v w s y K ↔ y = Then (out1 v w s) k := by unfold Out1 out1; rw [bind_run, then_then]; exact on_iff fun _ _ => h _
def outRepr (v : V) : M Unit := do let r ← repA v; out1 (.str r)
/-- a is self, level, str and the other arguments. -/
def msg (a : V × V × V × List V) : M V := do
  if (← truthM (← leM a.2.1 (← readP a.1 "debug"))) = true then do
    let n ← rangeM (← readP a.1 "indent"); Ut.eachM out1 (List.replicate n (st "   ")); out1 a.2.2.1; Ut.eachM outRepr a.2.2.2; let _ ← call "print"; return .none
  else return .none
def MsgAt (a : V × V × V × List V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "debug" w s y fun d s => LeM a.2.1 d w s y fun b s => Truth b w s y fun b s =>
  (b = true → ReadP a.1 "indent" w s y fun i s => RangeM i s y fun n => Ut.Each (fun v s K => Out1 v w s y K) (List.replicate n (.str (cs "   "))) s fun s => Out1 a.2.2.1 w s y fun s =>
    Ut.Each (fun v s K => RepW w y .whole v s fun r s => Out1 (.str r) w s y K) a.2.2.2 s fun s => On (w.ask "print" [] s) y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
theorem msg_iff {a w s y} : MsgAt a w s y ↔ y = msg a w s := by
  unfold MsgAt msg; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => leM_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => rangeM_iff fun _ => Ut.each_iff (f := out1) (fun _ _ _ _ h => out1_iff h) fun _ => out1_iff fun _ =>
    Ut.each_iff (f := outRepr) (fun _ _ _ _ h => by unfold outRepr; rw [bind_run, then_then]; exact repW_iff fun _ _ => out1_iff h) fun _ => on_iff fun _ _ => Iff.rfl) Iff.rfl
/-- `v - 1` -/
def minusOne (v : V) : M V := if isObj v = true then call "-" [v, .int 1] else match kdOf v with | .num i => return .int (i - 1) | .flt x => return fltV (F64.sub x (F64.ofInt 1)) | _ => raise (typeX (cs "unsupported operand type(s) for -: '" ++ (kindName v ++ cs "' and 'int'")))
def MinusOne {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "-" [v, .int 1] s) y K) ∧ (¬isObj v = true →
  (∀ i, kdOf v = .num i → K (.int (i - 1)) s) ∧ (∀ x, kdOf v = .flt x → K (fltV (F64.sub x (F64.ofInt 1))) s) ∧ ((∀ i, kdOf v ≠ .num i) → (∀ x, kdOf v ≠ .flt x) → y = (.error (typeX (cs "unsupported operand type(s) for -: '" ++ (kindName v ++ cs "' and 'int'"))), s)))
theorem minusOne_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : MinusOne v w s y K ↔ y = Then (minusOne v w s) k := by
  unfold MinusOne minusOne; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  cases kdOf v <;> simp [pure_run, then_ok, raise_run, then_error, h]
/-- The two: f gives the new self.indent. a is self and the arguments. -/
def stepMsg (f : V → M V) (a : V × List V) : M V := match a.2 with
  | [] => raise (Ut.indexX "tuple")
  | l :: _ => do if (← truthM (← leM l (← readP a.1 "debug"))) = true then do let i ← f (← readP a.1 "indent"); let _ ← setV a.1 "indent" i; let _ ← meth a.1 "msg" a.2; return .none else return .none
def msgin : V × List V → M V := stepMsg fun v => plusM "+" v (.int 1)
def msgout : V × List V → M V := stepMsg minusOne
def StepMsg (F : V → S → (V → S → Prop) → Prop) (a : V × List V) (w : World) (s : S) (y : R V) : Prop := (a.2 = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "tuple index out of range")), s)) ∧ ∀ l r, a.2 = l :: r →
  ReadP a.1 "debug" w s y fun d s => LeM l d w s y fun b s => Truth b w s y fun b s => (b = true → ReadP a.1 "indent" w s y fun i s => F i s fun i s => Put a.1 "indent" i w s y fun s => Meth a.1 "msg" a.2 w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
def MsginAt (a : V × List V) (w : World) (s : S) (y : R V) : Prop := StepMsg (fun i s K => PlusAt "+" i (.int 1) w s y K) a w s y
def MsgoutAt (a : V × List V) (w : World) (s : S) (y : R V) : Prop := StepMsg (fun i s K => MinusOne i w s y K) a w s y
theorem stepMsg_iff {F f a w s y} (h : ∀ v s K (k : V → S → R V), (∀ v s, K v s ↔ y = k v s) → (F v s K ↔ y = Then (f v w s) k)) : StepMsg F a w s y ↔ y = stepMsg f a w s := by
  unfold StepMsg stepMsg; rcases a with ⟨o, _ | ⟨l, r⟩⟩ <;> dsimp only
  · exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ _ q => by cases q⟩⟩
  · refine Iff.trans ⟨fun g => g.2 l r rfl, fun g => ⟨fun q => (by cases q), fun _ _ q => by cases q; exact g⟩⟩ ?_
    simp only [bind_run, ite_run]; exact readP_iff fun _ _ => leM_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => h _ _ _ _ fun _ _ => put_iff fun _ _ => meth_iff fun _ _ => Iff.rfl) Iff.rfl
theorem msgin_iff {a w s y} : MsginAt a w s y ↔ y = msgin a w s := stepMsg_iff fun _ _ _ _ h => plusAt_iff h
theorem msgout_iff {a w s y} : MsgoutAt a w s y ↔ y = msgout a w s := stepMsg_iff fun _ _ _ _ h => minusOne_iff h
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf
