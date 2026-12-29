import PyLean.TextLibs.Ut.Async

/-! Lib/unittest/mock.py, CPython 3.15.2: the sentinels (:314-338) and the helpers for signatures and kinds (:57-209, :310-311), with their laws. isinstance, issubclass, type and the functions of inspect are of the outside. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### The sentinels -/
def sentObjInit (name : V) : M V := do set "self.name" name; return .none
def SentObjInitAt (name : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s.put [(cs "self.name", name)])
theorem sentObjInit_iff {n w s y} : SentObjInitAt n w s y ↔ y = sentObjInit n w s := by unfold SentObjInitAt sentObjInit; simp only [bind_run, then_set]; exact Iff.rfl
/-- `'sentinel.%s' % self.name`: __repr__ and __reduce__ -/
def sentObjText (c : T) : M V := do return .str (cs "sentinel." ++ (← oneS (← sf c "name")))
def SentObjTextAt (c : T) (w : World) (s : S) (y : R V) : Prop := Self s c "name" y fun n => OneS n w s y fun t s => y = (.ok (.str (cs "sentinel." ++ t)), s)
theorem sentObjText_iff {c w s y} : SentObjTextAt c w s y ↔ y = sentObjText c w s := by unfold SentObjTextAt sentObjText; simp only [bind_run]; exact self_iff fun _ => oneS_iff fun _ _ => Iff.rfl
def sentInit : M V := fun w s => (do set "self._sentinels" (newV s 0 (.dict .nil)); return .none : M V) w s
def SentInitAt (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s.put [(cs "self._sentinels", newV s 0 (.dict .nil))])
theorem sentInit_iff {w s y} : SentInitAt w s y ↔ y = sentInit w s := by unfold SentInitAt sentInit; simp only [bind_run, then_set]; exact Iff.rfl
/-- `name == t`, for its truth -/
def nameIs (name : V) (t : String) : M Bool := match name with | .obj n => do truthM (← call "==" [.obj n, st t]) | v => return decide (v = st t)
def NameIs {β : Type} (name : V) (t : String) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop :=
  (∀ n, name = .obj n → On (w.ask "==" [.obj n, .str (cs t)] s) y fun b s => Truth b w s y K) ∧ ((∀ n, name ≠ .obj n) → (name = .str (cs t) → K true s) ∧ (¬name = .str (cs t) → K false s))
theorem nameIs_iff {β : Type} {v t w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : NameIs v t w s y K ↔ y = Then (nameIs v t w s) k := by
  have other : (∀ n, v ≠ .obj n) → nameIs v t w s = (.ok (decide (v = st t)), s) → (NameIs v t w s y K ↔ y = Then (nameIs v t w s) k) := fun q e => by
    rw [e, then_ok]; unfold NameIs
    by_cases p : v = st t
    · rw [decide_eq_true p, ← h]; exact ⟨fun l => (l.2 q).1 p, fun l => ⟨fun n z => absurd z (q n), fun _ => ⟨fun _ => l, fun z => absurd p z⟩⟩⟩
    · rw [decide_eq_false p, ← h]; exact ⟨fun l => (l.2 q).2 p, fun l => ⟨fun n z => absurd z (q n), fun _ => ⟨fun z => absurd z p, fun _ => l⟩⟩⟩
  cases v with
  | obj n =>
    unfold nameIs NameIs; simp only [bind_run, then_then, ask_run]
    refine Iff.trans ⟨fun l => l.1 n rfl, fun l => ⟨fun m z => (by cases z; exact l), fun z => absurd rfl (z n)⟩⟩ (on_iff fun _ _ => truth_iff h)
  | _ => exact other (fun _ z => by cases z) rfl
/-- A list, a dict or a bytearray cannot be the key of a dict. -/
def badKey : V → Option T | .dict (.dict _) => some (cs "list") | .dict (.cons (.meth b) _) => if b = cs "bytearray" then some b else none | .dict _ => some (cs "dict") | _ => none
def keyX (n : T) : X := typeX (cs "cannot use '" ++ (n ++ (cs "' as a dict key (unhashable type: '" ++ (n ++ cs "')"))))
def newSent (s : S) (name : V) : V := newV s 0 (V.list [cls "_SentinelObject", name])
/-- Without the attribute `self._sentinels` asks __getattr__ again, and so on. -/
def deepX : X := builtinX "RecursionError" ["RuntimeError"] (cs "maximum recursion depth exceeded")
def sentGet (name : V) : M V := do
  if (← nameIs name "__bases__") = true then raise (builtinX "AttributeError" [])
  else fun w s => match s.attrs (cs "self._sentinels") with
    | none => (.error deepX, s)
    | some d => match badKey name with
      | some n => (.error (keyX n), s)
      | none => match inner d with
        | .dict l => match (pairsOf l).find? (fun x => keyEq x.1 name) with
          | some x => (.ok x.2, s)
          | none => (do setIn "self._sentinels" (.dict (pairsV (pairsOf l ++ [(name, newSent s name)]))); return newSent s name : M V) w s
        | _ => (.error badShape, s)
def SentGetAt (name : V) (w : World) (s : S) (y : R V) : Prop := NameIs name "__bases__" w s y fun b s => (b = true → y = (.error (builtinX "AttributeError" []), s)) ∧ (¬b = true →
  (s.attrs (cs "self._sentinels") = none → y = (.error (builtinX "RecursionError" ["RuntimeError"] (cs "maximum recursion depth exceeded")), s)) ∧ ∀ d, s.attrs (cs "self._sentinels") = some d →
    (∀ n, badKey name = some n → y = (.error (typeX (cs "cannot use '" ++ (n ++ (cs "' as a dict key (unhashable type: '" ++ (n ++ cs "')"))))), s)) ∧ (badKey name = none →
      (∀ l, inner d = .dict l → FirstIn (fun x : V × V => keyEq x.1 name) (pairsOf l) (fun x => y = (.ok x.2, s))
        (y = (.ok (newV s 0 (V.list [.meth (cs "_SentinelObject"), name])), s.putIn (cs "self._sentinels") (.dict (pairsV (pairsOf l ++ [(name, newV s 0 (V.list [.meth (cs "_SentinelObject"), name]))]))))))
      ∧ ((∀ l, inner d ≠ .dict l) → y = (.error badShape, s))))
theorem sentGet_iff {n w s y} : SentGetAt n w s y ↔ y = sentGet n w s := by
  unfold SentGetAt sentGet; simp only [bind_run, ite_run]
  refine nameIs_iff fun b s => if_iff Iff.rfl ?_
  cases s.attrs (cs "self._sentinels") with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some d =>
    dsimp only
    refine Iff.trans ⟨fun l => l.2 d rfl, fun l => ⟨fun q => (by cases q), fun _ q => (by cases q; exact l)⟩⟩ ?_
    cases badKey n with
    | some t => exact ⟨fun l => l.1 t rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩
    | none =>
      dsimp only
      refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_
      have other : ∀ v : V, (∀ l, v ≠ .dict l) → ∀ P : V → Prop, (((∀ l, v = .dict l → P l) ∧ ((∀ l, v ≠ .dict l) → y = (.error badShape, s))) ↔ y = (.error badShape, s)) := fun v h P => ⟨fun l => l.2 h, fun l => ⟨fun _ q => absurd q (h _), fun _ => l⟩⟩
      generalize inner d = e
      cases e with
      | dict l =>
        refine Iff.trans ⟨fun q => q.1 l rfl, fun q => ⟨fun _ p => (by cases p; exact q), fun p => absurd rfl (p l)⟩⟩ ?_
        rw [firstIn_iff]; dsimp only
        cases (pairsOf l).find? (fun x => keyEq x.1 n) <;> exact Iff.rfl
      | _ => exact other _ (fun _ q => by cases q) _

/-- _Sentinel.__reduce__: the body is constant. -/
def sentModule : M V := return st "sentinel"

/-! ### Kinds of objects (:57-91, :154-182, :310-311) -/
def funTypes : V := V.list [cls "function", cls "method"]
/-- What is asked of the function of a method, or of obj itself -/
def coroutineLike (obj : V) : M V := do let r ← call "iscoroutinefunction" [obj]; if (← truthM r) = true then return r else call "inspect.isawaitable" [obj]
def CoroutineLike (w : World) (y : R V) (obj : V) (s : S) : Prop := On (w.ask "iscoroutinefunction" [obj] s) y fun r s => Truth r w s y fun b s => (b = true → y = (.ok r, s)) ∧ (¬b = true → y = w.ask "inspect.isawaitable" [obj] s)
theorem coroutineLike_iff {o w s y} : CoroutineLike w y o s ↔ y = coroutineLike o w s := by unfold CoroutineLike coroutineLike; simp only [bind_run, ite_run]; exact on_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl
def asyncOf (obj : V) : M V := do if (← hasM obj "__func__") = true then (do coroutineLike (← readA obj "__func__")) else coroutineLike obj
def AsyncOf (obj : V) (w : World) (y : R V) (s : S) : Prop := Has obj "__func__" w s y fun h s => (h = true → Read obj "__func__" w s y (CoroutineLike w y)) ∧ (¬h = true → CoroutineLike w y obj s)
theorem asyncOf_iff {o w s y} : AsyncOf o w y s ↔ y = asyncOf o w s := by unfold AsyncOf asyncOf; simp only [bind_run, ite_run]; exact has_iff fun _ _ => if_iff (read_iff fun _ _ => coroutineLike_iff) coroutineLike_iff
def isAsyncObj (obj : V) : M V := do
  if (← truthM (← call "_is_instance_mock" [obj])) = true then (do if (← askM "isinstance" obj (cls "AsyncMock")) = true then asyncOf obj else return .bool false) else asyncOf obj
def IsAsyncObjAt (obj : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_is_instance_mock" [obj] s) y fun m s => Truth m w s y fun m s =>
  (m = true → Ask "isinstance" obj (.meth (cs "AsyncMock")) w s y fun a s => (a = true → AsyncOf obj w y s) ∧ (¬a = true → y = (.ok (.bool false), s))) ∧ (¬m = true → AsyncOf obj w y s)
theorem isAsyncObj_iff {o w s y} : IsAsyncObjAt o w s y ↔ y = isAsyncObj o w s := by
  unfold IsAsyncObjAt isAsyncObj; simp only [bind_run, ite_run]
  exact on_iff fun _ _ => truth_iff fun _ _ => if_iff (ask_iff fun _ _ => if_iff asyncOf_iff Iff.rfl) asyncOf_iff
def isAsyncFunc (f : V) : M V := do if (← truthM (← getOr f "__code__" .none)) = true then call "iscoroutinefunction" [f] else return .bool false
def IsAsyncFuncAt (f : V) (w : World) (s : S) (y : R V) : Prop := GetOr f "__code__" .none w s y fun c s => Truth c w s y fun b s => (b = true → y = w.ask "iscoroutinefunction" [f] s) ∧ (¬b = true → y = (.ok (.bool false), s))
theorem isAsyncFunc_iff {o w s y} : IsAsyncFuncAt o w s y ↔ y = isAsyncFunc o w s := by unfold IsAsyncFuncAt isAsyncFunc; simp only [bind_run, ite_run]; exact getOr_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl
def isInstMock (o : V) : M V := do call "issubclass" [← call "type" [o], cls "NonCallableMock"]
def IsInstMockAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s) y fun t s => y = w.ask "issubclass" [t, .meth (cs "NonCallableMock")] s
theorem isInstMock_iff {o w s y} : IsInstMockAt o w s y ↔ y = isInstMock o w s := by unfold IsInstMockAt isInstMock; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
def isExc (o : V) : M V := do
  let r ← call "isinstance" [o, cls "BaseException"]
  if (← truthM r) = true then return r else do
    let r ← call "isinstance" [o, cls "type"]
    if (← truthM r) = true then call "issubclass" [o, cls "BaseException"] else return r
def IsExcAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "isinstance" [o, .meth (cs "BaseException")] s) y fun r s => Truth r w s y fun b s => (b = true → y = (.ok r, s)) ∧ (¬b = true →
  On (w.ask "isinstance" [o, .meth (cs "type")] s) y fun r s => Truth r w s y fun b s => (b = true → y = w.ask "issubclass" [o, .meth (cs "BaseException")] s) ∧ (¬b = true → y = (.ok r, s)))
theorem isExc_iff {o w s y} : IsExcAt o w s y ↔ y = isExc o w s := by unfold IsExcAt isExc; simp only [bind_run, ite_run, ask_run]; exact on_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl)
def extractMock (o : V) : M V := do if (← askM "isinstance" o funTypes) = true then (do if (← hasM o "mock") = true then readA o "mock" else return o) else return o
def ExtractMockAt (o : V) (w : World) (s : S) (y : R V) : Prop := Ask "isinstance" o (V.list [.meth (cs "function"), .meth (cs "method")]) w s y fun b s => (b = true → Has o "mock" w s y fun h s => (h = true → y = w.ask "getattr" [o, .str (cs "mock")] s) ∧ (¬h = true → y = (.ok o, s))) ∧ (¬b = true → y = (.ok o, s))
theorem extractMock_iff {o w s y} : ExtractMockAt o w s y ↔ y = extractMock o w s := by unfold ExtractMockAt extractMock; simp only [bind_run, ite_run]; exact ask_iff fun _ _ => if_iff (has_iff fun _ _ => if_iff Iff.rfl Iff.rfl) Iff.rfl
def callableU (o : V) : M V := do
  if (← askM "isinstance" o (cls "type")) = true then return .bool true
  else if (← askM "isinstance" o (V.list [cls "staticmethod", cls "classmethod", cls "method"])) = true then do call "_callable" [← readP o "__func__"]
  else if (← getOr o "__call__" .none) ≠ .none then return .bool true else return .bool false
def CallableAt (o : V) (w : World) (s : S) (y : R V) : Prop := Ask "isinstance" o (.meth (cs "type")) w s y fun b s => (b = true → y = (.ok (.bool true), s)) ∧ (¬b = true →
  Ask "isinstance" o (V.list [.meth (cs "staticmethod"), .meth (cs "classmethod"), .meth (cs "method")]) w s y fun b s => (b = true → ReadP o "__func__" w s y fun f s => y = w.ask "_callable" [f] s) ∧ (¬b = true →
    GetOr o "__call__" .none w s y fun c s => (c ≠ .none → y = (.ok (.bool true), s)) ∧ (¬c ≠ .none → y = (.ok (.bool false), s))))
theorem callable_iff {o w s y} : CallableAt o w s y ↔ y = callableU o w s := by
  unfold CallableAt callableU; simp only [bind_run, ite_run]; exact ask_iff fun _ _ => if_iff Iff.rfl (ask_iff fun _ _ => if_iff (readP_iff fun _ _ => Iff.rfl) (getOr_iff fun _ _ => if_iff Iff.rfl Iff.rfl))
def isListU (o : V) : M V := do let t ← call "type" [o]; return .bool (decide (t = cls "list" ∨ t = cls "tuple"))
def IsListAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s) y fun t s => (t = .meth (cs "list") ∨ t = .meth (cs "tuple") → y = (.ok (.bool true), s)) ∧ (¬(t = .meth (cs "list") ∨ t = .meth (cs "tuple")) → y = (.ok (.bool false), s))
theorem isListU_iff {o w s y} : IsListAt o w s y ↔ y = isListU o w s := by
  unfold IsListAt isListU; rw [bind_run]; refine on_iff fun t s => (if_iff Iff.rfl Iff.rfl).trans ?_
  by_cases h : t = .meth (cs "list") ∨ t = .meth (cs "tuple")
  · rw [if_pos h, pure_run, show decide (t = cls "list" ∨ t = cls "tuple") = true from decide_eq_true h]
  · rw [if_neg h, pure_run, show decide (t = cls "list" ∨ t = cls "tuple") = false from decide_eq_false h]
def anyCall : List V → M V
  | [] => return .bool false
  | b :: l => do if (← meth (← readA b "__dict__") "get" [st "__call__"]) ≠ .none then return .bool true else anyCall l
def AnyCall (w : World) (y : R V) : List V → S → Prop
  | [], s => y = (.ok (.bool false), s)
  | b :: l, s => Read b "__dict__" w s y fun d s => Meth d "get" [.str (cs "__call__")] w s y fun c s => (c ≠ .none → y = (.ok (.bool true), s)) ∧ (¬c ≠ .none → AnyCall w y l s)
theorem anyCall_iff {w y} : ∀ {l s}, AnyCall w y l s ↔ y = anyCall l w s
  | [], _ => Iff.rfl
  | b :: l, s => by unfold AnyCall anyCall; simp only [bind_run, ite_run]; exact read_iff fun _ _ => meth_iff fun _ _ => if_iff Iff.rfl anyCall_iff
def instCallable (o : V) : M V := do
  if (← askM "isinstance" o (cls "type")) = true then do
    match (← readA o "__mro__").members with | some l => anyCall (o :: l) | none => raise badShape
  else do let c ← getOr o "__call__" .none; if c ≠ .none then return .bool true else return .bool false
def InstCallableAt (o : V) (w : World) (s : S) (y : R V) : Prop := Ask "isinstance" o (.meth (cs "type")) w s y fun b s =>
  (b = true → Read o "__mro__" w s y fun m s => (∀ l, m.members = some l → AnyCall w y (o :: l) s) ∧ (m.members = none → y = (.error badShape, s))) ∧
  (¬b = true → GetOr o "__call__" .none w s y fun c s => (c ≠ .none → y = (.ok (.bool true), s)) ∧ (¬c ≠ .none → y = (.ok (.bool false), s)))
theorem instCallable_iff {o w s y} : InstCallableAt o w s y ↔ y = instCallable o w s := by
  unfold InstCallableAt instCallable; simp only [bind_run, ite_run]
  refine ask_iff fun _ _ => if_iff (read_iff fun m s => opt_iff.trans ?_) (getOr_iff fun _ _ => if_iff Iff.rfl Iff.rfl)
  cases m.members with | some _ => exact anyCall_iff | none => exact Iff.rfl
/-- `'__%s__' % name[2:-2] == name` for a text -/
def isMagicT (n : T) : Bool := decide (cs "__" ++ (((n.drop 2).take (n.length - 4)) ++ cs "__") = n)
def isMagic (n : V) : M V := match n with | .str t => return .bool (isMagicT t) | _ => raise badShape
theorem isMagicT_iff {n : T} : isMagicT n = true ↔ ∃ m, n = cs "__" ++ (m ++ cs "__") := by
  unfold isMagicT; rw [decide_eq_true_iff]
  refine ⟨fun h => ⟨_, h.symm⟩, fun ⟨m, h⟩ => ?_⟩
  subst h
  have a : ((cs "__" ++ (m ++ cs "__")).drop 2).take ((cs "__" ++ (m ++ cs "__")).length - 4) = m := by
    have e : (cs "__" ++ (m ++ cs "__")).length - 4 = m.length := by simp only [List.length_append, show (cs "__").length = 2 from rfl]; omega
    rw [e, show (cs "__" ++ (m ++ cs "__")).drop 2 = m ++ cs "__" from rfl, List.take_left]
  rw [a]
/-- True just for the texts __m__, `____` with an empty m among them -/
def IsMagicAt (n : V) (_ : World) (s : S) (y : R V) : Prop := (∀ t, n = .str t → ((∃ m, t = cs "__" ++ (m ++ cs "__")) → y = (.ok (.bool true), s)) ∧ ((¬∃ m, t = cs "__" ++ (m ++ cs "__")) → y = (.ok (.bool false), s))) ∧ ((∀ t, n ≠ .str t) → y = (.error badShape, s))
theorem isMagic_iff {n w s y} : IsMagicAt n w s y ↔ y = isMagic n w s := by
  have other : ∀ v : V, (∀ l, v ≠ .str l) → (IsMagicAt v w s y ↔ y = (.error badShape, s)) := fun v h => ⟨fun l => l.2 h, fun l => ⟨fun _ q => absurd q (h _), fun _ => l⟩⟩
  cases n with
  | str t =>
    refine Iff.trans ⟨fun l => l.1 t rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => absurd rfl (q t)⟩⟩ ?_
    rw [← isMagicT_iff]; show _ ↔ y = (.ok (.bool (isMagicT t)), s)
    cases isMagicT t
    · exact ⟨fun l => l.2 (by decide), fun l => ⟨fun q => (by cases q), fun _ => l⟩⟩
    · exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => absurd rfl q⟩⟩
  | _ => exact other _ fun _ q => by cases q

/-! ### Signatures (:94-151, :185-209) -/
/-- The end of _get_signature_object -/
def sigOf (func eat : V) : M V := do
  let f ← (do if (← truthM eat) = true then call "partial" [func, .none] else return func : M V)
  tryX (do let g ← call "inspect.signature" [f] [(cs "annotation_format", .int 3)]; return V.list [func, g]) ["ValueError"] fun _ => return .none
def SigOf (func eat : V) (w : World) (y : R V) (s : S) : Prop := Truth eat w s y fun b s =>
  let ask := fun f s => Or (w.ask "inspect.signature" [f] s [(cs "annotation_format", .int 3)]) ["ValueError"] y (fun _ s => y = (.ok .none, s)) fun g s => y = (.ok (.cons func (.cons g .nil)), s)
  (b = true → On (w.ask "partial" [func, .none] s) y ask) ∧ (¬b = true → ask func s)
theorem sigOf_iff {f e w y s} : SigOf f e w y s ↔ y = sigOf f e w s := by
  unfold SigOf sigOf; simp only [bind_run, then_then, ite_run, then_ite, ask_run, try_run, pure_run, then_ok]
  have ask : ∀ g s, Or (w.ask "inspect.signature" [g] s [(cs "annotation_format", .int 3)]) ["ValueError"] y (fun _ s => y = (.ok .none, s)) (fun g s => y = (.ok (.cons f (.cons g .nil)), s)) ↔ y = _ := fun g s => or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  refine truth_iff fun _ _ => if_iff (on_iff fun g s => (ask g s).trans ?_) ((ask f _).trans ?_)
  · rcases w.ask "inspect.signature" [g] s [(cs "annotation_format", .int 3)] with ⟨e | v, s⟩ <;> rfl
  · rcases w.ask "inspect.signature" [f] _ [(cs "annotation_format", .int 3)] with ⟨e | v, s⟩ <;> rfl
abbrev SigArgs := V × V × V
/-- For what is not to be modelled as a class -/
def sigOther (a : SigArgs) : M V := do
  if (← askM "isinstance" a.1 (V.list [cls "classmethod", cls "staticmethod"])) = true then do
    if (← askM "isinstance" a.1 (cls "classmethod")) = true then (do sigOf (← readA a.1 "__func__") (.bool true)) else (do sigOf (← readA a.1 "__func__") a.2.2)
  else if (← askM "isinstance" a.1 funTypes) = true then sigOf a.1 a.2.2
  else attrElse a.1 "__call__" (return .none) fun f => sigOf f a.2.2
def SigOther (a : SigArgs) (w : World) (y : R V) (s : S) : Prop := Ask "isinstance" a.1 (V.list [.meth (cs "classmethod"), .meth (cs "staticmethod")]) w s y fun b s =>
  (b = true → Ask "isinstance" a.1 (.meth (cs "classmethod")) w s y fun c s => (c = true → Read a.1 "__func__" w s y fun f s => SigOf f (.bool true) w y s) ∧ (¬c = true → Read a.1 "__func__" w s y fun f s => SigOf f a.2.2 w y s)) ∧
  (¬b = true → Ask "isinstance" a.1 (V.list [.meth (cs "function"), .meth (cs "method")]) w s y fun b s => (b = true → SigOf a.1 a.2.2 w y s) ∧ (¬b = true → AttrElse a.1 "__call__" w s y (fun s => y = (.ok .none, s)) fun f s => SigOf f a.2.2 w y s))
theorem sigOther_iff {a w y s} : SigOther a w y s ↔ y = sigOther a w s := by
  unfold SigOther sigOther; simp only [bind_run, ite_run]
  exact ask_iff fun _ _ => if_iff (ask_iff fun _ _ => if_iff (read_iff fun _ _ => sigOf_iff) (read_iff fun _ _ => sigOf_iff)) (ask_iff fun _ _ => if_iff sigOf_iff (attrElse_iff (fun _ => Iff.rfl) fun _ _ => sigOf_iff))
def getSig (a : SigArgs) : M V := do
  if (← askM "isinstance" a.1 (cls "type")) = true then (do if (← truthM a.2.1) = true then sigOther a else do sigOf (← readA a.1 "__init__") (.bool true)) else sigOther a
def GetSigAt (a : SigArgs) (w : World) (s : S) (y : R V) : Prop := Ask "isinstance" a.1 (.meth (cs "type")) w s y fun t s =>
  (t = true → Truth a.2.1 w s y fun i s => (i = true → SigOther a w y s) ∧ (¬i = true → Read a.1 "__init__" w s y fun f s => SigOf f (.bool true) w y s)) ∧ (¬t = true → SigOther a w y s)
theorem getSig_iff {a w s y} : GetSigAt a w s y ↔ y = getSig a w s := by
  unfold GetSigAt getSig; simp only [bind_run, ite_run]
  exact ask_iff fun _ _ => if_iff (truth_iff fun _ _ => if_iff sigOther_iff (read_iff fun _ _ => sigOf_iff)) sigOther_iff
def detailNames : List String := ["__name__", "__doc__", "__text_signature__", "__module__", "__defaults__", "__kwdefaults__"]
def copyOne (f g : V) (n : String) : M Unit := tryX (do let v ← readA f n; let _ ← call "setattr" [g, st n, v]; return ()) ["AttributeError"] fun _ => return ()
def copyAll (f g : V) : List String → M V | [] => return .none | n :: l => do copyOne f g n; copyAll f g l
def copyDetails (f g : V) : M V := copyAll f g detailNames
def CopyAll (f g : V) (w : World) (y : R V) : List String → S → Prop
  | [], s => y = (.ok .none, s)
  | n :: l, s => Or (w.ask "getattr" [f, .str (cs n)] s) ["AttributeError"] y (fun _ s => CopyAll f g w y l s) fun v s => Or (w.ask "setattr" [g, .str (cs n), v] s) ["AttributeError"] y (fun _ s => CopyAll f g w y l s) fun _ s => CopyAll f g w y l s
theorem copyAll_iff {f g w y} : ∀ {l s}, CopyAll f g w y l s ↔ y = copyAll f g l w s
  | [], _ => Iff.rfl
  | n :: l, s => by
    unfold CopyAll copyAll copyOne; simp only [bind_run, try_run, then_else, pure_run, then_ok, readA, ask_run, st]
    refine (or_iff (fun _ _ => copyAll_iff) fun _ _ => or_iff (fun _ _ => copyAll_iff) fun _ _ => copyAll_iff).trans ?_
    rcases w.ask "getattr" [f, .str (cs n)] s with ⟨e | v, t⟩
    · rfl
    · dsimp only [Else, Then]; rcases w.ask "setattr" [g, .str (cs n), v] t with ⟨e | v, t⟩ <;> rfl
def CopyDetailsAt (f g : V) (w : World) (s : S) (y : R V) : Prop := CopyAll f g w y ["__name__", "__doc__", "__text_signature__", "__module__", "__defaults__", "__kwdefaults__"] s
theorem copyDetails_iff {f g w s y} : CopyDetailsAt f g w s y ↔ y = copyDetails f g w s := copyAll_iff
/-- `func, sig = v` of a pair -/
def SigPair (v : V) (s : S) (y : R V) (K : V → V → Prop) : Prop := (∀ a b, v = .cons a (.cons b .nil) → K a b) ∧ ((∀ a b, v ≠ .cons a (.cons b .nil)) → y = (.error badShape, s))
def sigPair (v : V) (k : V → V → M V) : M V := match v with | .cons a (.cons b .nil) => k a b | _ => raise badShape
theorem sigPair_iff {v w s y K} {k : V → V → M V} (h : ∀ a b, K a b ↔ y = k a b w s) : SigPair v s y K ↔ y = sigPair v k w s := by
  unfold SigPair sigPair; split
  · exact Iff.trans ⟨fun l => l.1 _ _ rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun q => absurd rfl (q _ _)⟩⟩ (h _ _)
  · next n => exact ⟨fun l => l.2 fun a b q => n a b q, fun l => ⟨fun a b q => absurd q (n a b), fun _ => l⟩⟩
def checkerOf (who : String) (sig : V) : V := V.list [cls (who ++ ".<locals>.checksig"), sig]
/-- checksig(*args, **kwargs) of _set_signature -/
def checksig (sig : V) (args : List V) (kw : Names) : M V := do let _ ← methK sig "bind" args kw; return .none
def ChecksigAt (sig : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := MethK sig "bind" args kw w s y fun _ s => y = (.ok .none, s)
theorem checksig_iff {g a k w s y} : ChecksigAt g a k w s y ↔ y = checksig g a k w s := by unfold ChecksigAt checksig; rw [bind_run]; exact methK_iff fun _ _ => Iff.rfl
/-- checksig(self, /, *args, **kwargs) of _check_signature: it stands in the class of the mock, so that the first argument is the mock, which is dropped and not looked at. -/
def noSelfX : X := typeX (cs "_check_signature.<locals>.checksig() missing 1 required positional argument: 'self'")
/-- d is what checksig has as __defaults__, a tuple or None: _copy_func_details gives it those of func. self is its only parameter with a place, so the last member of a tuple d stands for a self that is not given, and is dropped as this is. -/
def checksigSelf (d sig : V) (args : List V) (kw : Names) : M V := match args with | [] => (match d with | .cons _ _ => checksig sig [] kw | _ => raise noSelfX) | _ :: l => checksig sig l kw
def ChecksigSelfAt (d sig : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop :=
  (args = [] → ((∃ a l, d = .cons a l) → MethK sig "bind" [] kw w s y fun _ s => y = (.ok .none, s)) ∧
    ((¬∃ a l, d = .cons a l) → y = (.error (builtinX "TypeError" [] (cs "_check_signature.<locals>.checksig() missing 1 required positional argument: 'self'")), s))) ∧
  ∀ x l, args = x :: l → MethK sig "bind" l kw w s y fun _ s => y = (.ok .none, s)
theorem checksigSelf_iff {d g a k w s y} : ChecksigSelfAt d g a k w s y ↔ y = checksigSelf d g a k w s := by
  unfold ChecksigSelfAt checksigSelf
  cases a with
  | nil =>
    refine Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ _ q => by cases q⟩⟩ ?_
    have other : (¬∃ a l, d = .cons a l) → ((((∃ a l, d = .cons a l) → MethK g "bind" [] k w s y fun _ s => y = (.ok .none, s)) ∧ ((¬∃ a l, d = .cons a l) → y = (.error noSelfX, s))) ↔ y = (.error noSelfX, s)) :=
      fun h => ⟨fun l => l.2 h, fun l => ⟨fun q => absurd q h, fun _ => l⟩⟩
    cases d with
    | cons a l => exact Iff.trans ⟨fun h => h.1 ⟨a, l, rfl⟩, fun h => ⟨fun _ => h, fun q => absurd ⟨a, l, rfl⟩ q⟩⟩ checksig_iff
    | _ => exact other fun ⟨_, _, q⟩ => by cases q
  | cons x l => exact Iff.trans ⟨fun h => h.2 x l rfl, fun h => ⟨fun q => (by cases q), fun _ _ q => by cases q; exact h⟩⟩ checksig_iff
abbrev CheckArgs := V × V × V × Option V
def checkSigU (func mock skip inst : V) : M V := do
  let r ← call "_get_signature_object" [func, inst, skip]
  if r = .none then return .none else sigPair r fun f g => do
    let _ ← call "_copy_func_details" [f, checkerOf "_check_signature" g]
    let _ ← call "setattr" [← call "type" [mock], st "_mock_check_sig", checkerOf "_check_signature" g]
    let _ ← call "setattr" [← call "type" [mock], st "__signature__", g]
    return .none
def checkSig (a : CheckArgs) : M V := checkSigU a.1 a.2.1 a.2.2.1 (dflt a.2.2.2 (.bool false))
def CheckSigAt (a : CheckArgs) (w : World) (s : S) (y : R V) : Prop := ∀ i, Arg a.2.2.2 (.bool false) i → On (w.ask "_get_signature_object" [a.1, i, a.2.2.1] s) y fun r s => (r = .none → y = (.ok .none, s)) ∧ (¬r = .none → SigPair r s y fun f g =>
  let ck : V := V.list [.meth (cs "_check_signature.<locals>.checksig"), g]
  On (w.ask "_copy_func_details" [f, ck] s) y fun _ s => On (w.ask "type" [a.2.1] s) y fun t s => On (w.ask "setattr" [t, .str (cs "_mock_check_sig"), ck] s) y fun _ s => On (w.ask "type" [a.2.1] s) y fun t s => On (w.ask "setattr" [t, .str (cs "__signature__"), g] s) y fun _ s => y = (.ok .none, s))
theorem checkSig_iff {a w s y} : CheckSigAt a w s y ↔ y = checkSig a w s := by
  unfold CheckSigAt checkSig; rw [one_iff fun _ => arg_iff]; unfold checkSigU; simp only [bind_run, ite_run, ask_run]
  exact on_iff fun _ _ => if_iff Iff.rfl (sigPair_iff fun _ _ => by simp only [bind_run, ask_run]; exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
def funSrc (n : T) : T := cs "def " ++ (n ++ cs "(*args, **kwargs):\n    _checksig_(*args, **kwargs)\n    return mock(*args, **kwargs)")
/-- The answer of the call exec(src, context) stands for context[name] behind it. -/
def setSigU (mock orig inst : V) : M V := do
  let r ← call "_get_signature_object" [orig, inst, ← call "isinstance" [orig, cls "type"]]
  if r = .none then return mock else sigPair r fun f g => do
    let _ ← call "_copy_func_details" [f, checkerOf "_set_signature" g]
    match ← readP orig "__name__" with
    | .str n => do
      let ok ← truthM (← call "isidentifier" [.str n])
      let c ← call "exec" [.str (funSrc (if ok = true then n else cs "funcopy")), dictV [(cs "_checksig_", checkerOf "_set_signature" g), (cs "mock", mock)]]
      let _ ← call "_setup_func" [c, mock, g]
      return c
    | _ => raise badShape
def setSig (a : V × V × Option V) : M V := setSigU a.1 a.2.1 (dflt a.2.2 (.bool false))
def SetSigAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ i, Arg a.2.2 (.bool false) i → On (w.ask "isinstance" [a.2.1, .meth (cs "type")] s) y fun skip s => On (w.ask "_get_signature_object" [a.2.1, i, skip] s) y fun r s => (r = .none → y = (.ok a.1, s)) ∧ (¬r = .none → SigPair r s y fun f g =>
  let ck : V := V.list [.meth (cs "_set_signature.<locals>.checksig"), g]
  On (w.ask "_copy_func_details" [f, ck] s) y fun _ s => ReadP a.2.1 "__name__" w s y fun n s => (∀ n', n = .str n' → On (w.ask "isidentifier" [n] s) y fun b s => Truth b w s y fun b s => ∀ m, (b = true → m = n') → (¬b = true → m = cs "funcopy") →
    On (w.ask "exec" [.str (cs "def " ++ (m ++ cs "(*args, **kwargs):\n    _checksig_(*args, **kwargs)\n    return mock(*args, **kwargs)")), dictV [(cs "_checksig_", ck), (cs "mock", a.1)]] s) y fun c s => On (w.ask "_setup_func" [c, a.1, g] s) y fun _ s => y = (.ok c, s)) ∧ ((∀ n', n ≠ .str n') → y = (.error badShape, s)))
theorem setSig_iff {a w s y} : SetSigAt a w s y ↔ y = setSig a w s := by
  unfold SetSigAt setSig; rw [one_iff fun _ => arg_iff]; unfold setSigU; simp only [bind_run, ite_run, ask_run]
  refine on_iff fun _ _ => on_iff fun _ _ => if_iff Iff.rfl (sigPair_iff fun f g => ?_)
  simp only [bind_run, ask_run]
  refine on_iff fun _ _ => readP_iff fun n s => ?_
  have other : ∀ v : V, (∀ l, v ≠ .str l) → ∀ P : T → Prop, (((∀ l, v = .str l → P l) ∧ ((∀ l, v ≠ .str l) → y = (.error badShape, s))) ↔ y = (.error badShape, s)) := fun v h P => ⟨fun l => l.2 h, fun l => ⟨fun _ q => absurd q (h _), fun _ => l⟩⟩
  cases n with
  | str n =>
    refine Iff.trans ⟨fun q => q.1 n rfl, fun q => ⟨fun _ p => (by cases p; exact q), fun p => absurd rfl (p n)⟩⟩ ?_
    simp only [bind_run, ask_run]
    refine on_iff fun _ _ => truth_iff fun b s => ?_
    cases b
    · exact Iff.trans ⟨fun l => l _ (fun q => by cases q) fun _ => rfl, fun l m _ q => by rw [q (by decide)]; exact l⟩ (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
    · exact Iff.trans ⟨fun l => l _ (fun _ => rfl) fun q => absurd rfl q, fun l m q _ => by rw [q rfl]; exact l⟩ (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
  | _ => exact other _ (fun _ q => by cases q) _
end PyLean.TextLibs.Pdb.Out.Dt.Ut
