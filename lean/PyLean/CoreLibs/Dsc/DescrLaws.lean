import PyLean.CoreLibs.Dsc.Descr

/-! The laws of the descriptors of C types and of the method-wrapper objects, and their proofs -/

namespace PyLean.CoreLibs.Dsc

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Mobj

variable {O E S α β : Type}

/-- v is the name of the descriptor in a text: the text of d_name, or '?' when this is NULL or no str. -/
def Shown (N : DsEnv O E S) (d : O) (v : String) : Prop := (∃ n, N.dName d = some n ∧ N.chars n = some v) ∨ ((∀ n, N.dName d = some n → N.chars n = none) ∧ v = "?")
theorem shown_iff {N : DsEnv O E S} {d : O} {v : String} : Shown N d v ↔ v = shown N (descrName_ N d) := by
  unfold Shown descrName_ shown
  cases N.dName d with
  | none => simp
  | some n => cases h : N.chars n <;> simp [h, eq_comm]

/-! ### repr, get and set -/
def ReprAt (N : DsEnv O E S) (d : O) (v kind : String) (s : S) (y : Res E S String) : Prop :=
  (N.dType d = N.objectT → y = (.ok s!"<{kind} '{v}'>", s)) ∧ (N.dType d ≠ N.objectT → y = (.ok s!"<{kind} '{v}' of '{N.tpName (N.dType d) s}' objects>", s))
/-- The type of obj has to be d_type or a subtype; then K. -/
def AppliesAt (N : DsEnv O E S) (d : O) (v : String) (obj : O) (s : S) (y : Res E S β) (K : Prop) : Prop :=
  (¬N.isSubtype (N.typeOf obj s) (N.dType d) s = true → y = (.error (.new "TypeError" s!"descriptor '{v}' for '{cut100 (N.tpName (N.dType d) s)}' objects doesn't apply to a '{cut100 (N.tpName (N.typeOf obj s) s)}' object"), s)) ∧
  (¬¬N.isSubtype (N.typeOf obj s) (N.dType d) s = true → K)
/-- The class is type, or that of obj when type is not given. -/
def ClassGetAt (N : DsEnv O E S) (d : O) (v : String) (obj type : Option O) (s : S) (y : Res E S O) : Prop :=
  (type = none → obj = none → y = (.error (.new "TypeError" s!"descriptor '{v}' for type '{cut100 (N.tpName (N.dType d) s)}' needs either an object or a type"), s)) ∧
  ∀ t, (type = some t ∨ (type = none ∧ ∃ o, obj = some o ∧ t = N.typeOf o s)) →
    (¬N.isType t = true → y = (.error (.new "TypeError" s!"descriptor '{v}' for type '{cut100 (N.tpName (N.dType d) s)}' needs a type, not a '{cut100 (N.tpName (N.typeOf t s) s)}' as arg 2"), s)) ∧ (¬¬N.isType t = true →
    (¬N.isSubtype t (N.dType d) s = true → y = (.error (.new "TypeError" s!"descriptor '{v}' requires a subtype of '{cut100 (N.tpName (N.dType d) s)}' but received '{cut100 (N.tpName t s)}'"), s)) ∧ (¬¬N.isSubtype t (N.dType d) s = true →
    ((N.dMethod d).flags &&& 0x200 ≠ 0 → Out (N.newCMethod (N.dMethod d) t (some (N.dType d)) s) y id) ∧ (¬(N.dMethod d).flags &&& 0x200 ≠ 0 → Out (N.newCMethod (N.dMethod d) t none s) y id)))
structure GetFns where
  repr1 : ∀ {O E S : Type}, DsEnv O E S → [DecidableEq O] → O → L E S String
  repr2 : ∀ {O E S : Type}, DsEnv O E S → [DecidableEq O] → O → L E S String
  repr3 : ∀ {O E S : Type}, DsEnv O E S → [DecidableEq O] → O → L E S String
  repr4 : ∀ {O E S : Type}, DsEnv O E S → [DecidableEq O] → O → L E S String
  descrRepr : ∀ {O E S : Type}, DsEnv O E S → [DecidableEq O] → O → String → L E S String
  name : ∀ {O E S : Type}, DsEnv O E S → O → Option O
  classmethodGet : ∀ {O E S : Type}, DsEnv O E S → O → Option O → Option O → L E S O
  memberGet : ∀ {O E S : Type}, DsEnv O E S → O → Option O → L E S O
  getsetGet : ∀ {O E S : Type}, DsEnv O E S → O → Option O → L E S O
  setCheck : ∀ {O E S : Type}, DsEnv O E S → O → O → Option O → L E S Unit
  memberSet : ∀ {O E S : Type}, DsEnv O E S → O → O → Option O → L E S Unit
  getsetSet : ∀ {O E S : Type}, DsEnv O E S → O → O → Option O → L E S Unit
def getFns : GetFns := ⟨methodRepr_, memberRepr_, getsetRepr_, wrapperdescrRepr_, descrRepr_, descrName_, classmethodGet_, memberGet_, getsetGet_, setCheck_, memberSet_, getsetSet_⟩

structure GetAt (F : GetFns) {O E S : Type} [DecidableEq O] (N : DsEnv O E S) (s : S) (d x : O) (v kind : String) (obj type : Option O) : Prop where
  name : (∀ n t, N.dName d = some n → N.chars n = some t → F.name N d = some n) ∧ ((∀ n, N.dName d = some n → N.chars n = none) → F.name N d = none)
  descrRepr : ∀ y, ReprAt N d v kind s y ↔ Gives (F.descrRepr N d kind) s y
  repr1 : ∀ y, ReprAt N d v "method" s y ↔ Gives (F.repr1 N d) s y
  repr2 : ∀ y, ReprAt N d v "member" s y ↔ Gives (F.repr2 N d) s y
  repr3 : ∀ y, ReprAt N d v "attribute" s y ↔ Gives (F.repr3 N d) s y
  repr4 : ∀ y, ReprAt N d v "slot wrapper" s y ↔ Gives (F.repr4 N d) s y
  classmethodGet : ∀ y, ClassGetAt N d v obj type s y ↔ Gives (F.classmethodGet N d obj type) s y
  memberGet : ∀ y, Opt obj (y = (.ok d, s)) (fun o => AppliesAt N d v o s y
    (((N.dMember d).flags &&& 2 ≠ 0 → Ask (N.audit "object.__getattr__" o (N.dMember d).name s) y fun _ s => Out (N.memberGet o (N.dMember d) s) y id) ∧ (¬(N.dMember d).flags &&& 2 ≠ 0 → Out (N.memberGet o (N.dMember d) s) y id))) ↔ Gives (F.memberGet N d obj) s y
  getsetGet : ∀ y, Opt obj (y = (.ok d, s)) (fun o => AppliesAt N d v o s y
    ((∀ g, (N.dGetset d).get = some g → Out (N.callGet g o (N.dGetset d).closure s) y id) ∧ ((N.dGetset d).get = none → y = (.error (.new "AttributeError" s!"attribute '{v}' of '{cut100 (N.tpName (N.dType d) s)}' objects is not readable"), s)))) ↔ Gives (F.getsetGet N d obj) s y
  setCheck : ∀ y, AppliesAt N d v x s y (y = (.ok (), s)) ↔ Gives (F.setCheck N d x obj) s y
  /-- obj is the value here, and nothing for a deletion. -/
  memberSet : ∀ y, AppliesAt N d v x s y (Out (N.memberSet x (N.dMember d) obj s) y id) ↔ Gives (F.memberSet N d x obj) s y
  getsetSet : ∀ y, AppliesAt N d v x s y
    ((∀ g, (N.dGetset d).set = some g → Out (N.callSet g x obj (N.dGetset d).closure s) y id) ∧ ((N.dGetset d).set = none → y = (.error (.new "AttributeError" s!"attribute '{v}' of '{cut100 (N.tpName (N.dType d) s)}' objects is not writable"), s))) ↔ Gives (F.getsetSet N d x obj) s y
def GetLaw (F : GetFns) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : DsEnv O E S) s d x v kind obj type, Shown N d v → GetAt F N s d x v kind obj type
def GetLaws : Prop := GetLaw getFns

theorem repr_iff [DecidableEq O] {N : DsEnv O E S} {d : O} {kind : String} {s y} : ReprAt N d (shown N (descrName_ N d)) kind s y ↔ Gives (descrRepr_ N d kind) s y := if_iff gives_pure gives_pure
theorem applies_iff {N : DsEnv O E S} {d obj : O} {k : L E S β} {K : Prop} {s y} (h : K ↔ Gives k s y) : AppliesAt N d (shown N (descrName_ N d)) obj s y K ↔ Gives (descrCheck_ N d obj >>= fun _ => k) s y := by
  show _ ↔ Gives ((if ¬N.isSubtype (N.typeOf obj s) (N.dType d) s = true then _ else _) >>= fun _ => k) s y
  rw [ite_bind]; exact if_iff fail_bind (h.trans (pure_bind_iff (a := ()) (k := fun _ => k)).symm)
theorem setCheck_iff {N : DsEnv O E S} {d obj : O} {v : Option O} {k : L E S β} {K : Prop} {s y} (h : K ↔ Gives k s y) : AppliesAt N d (shown N (descrName_ N d)) obj s y K ↔ Gives (setCheck_ N d obj v >>= fun _ => k) s y := applies_iff h
theorem classGet_iff {N : DsEnv O E S} {d : O} {obj type : Option O} {s y} : ClassGetAt N d (shown N (descrName_ N d)) obj type s y ↔ Gives (classmethodGet_ N d obj type) s y := by
  have step : ∀ t, ((¬N.isType t = true → y = (.error (.new "TypeError" s!"descriptor '{shown N (descrName_ N d)}' for type '{cut100 (N.tpName (N.dType d) s)}' needs a type, not a '{cut100 (N.tpName (N.typeOf t s) s)}' as arg 2"), s)) ∧ (¬¬N.isType t = true →
    (¬N.isSubtype t (N.dType d) s = true → y = (.error (.new "TypeError" s!"descriptor '{shown N (descrName_ N d)}' requires a subtype of '{cut100 (N.tpName (N.dType d) s)}' but received '{cut100 (N.tpName t s)}'"), s)) ∧ (¬¬N.isSubtype t (N.dType d) s = true →
    ((N.dMethod d).flags &&& 0x200 ≠ 0 → Out (N.newCMethod (N.dMethod d) t (some (N.dType d)) s) y id) ∧ (¬(N.dMethod d).flags &&& 0x200 ≠ 0 → Out (N.newCMethod (N.dMethod d) t none s) y id)))) ↔
    Gives (if ¬N.isType t = true then fail "TypeError" s!"descriptor '{shown N (descrName_ N d)}' for type '{cut100 (N.tpName (N.dType d) s)}' needs a type, not a '{cut100 (N.tpName (N.typeOf t s) s)}' as arg 2" else
      if ¬N.isSubtype t (N.dType d) s = true then fail "TypeError" s!"descriptor '{shown N (descrName_ N d)}' requires a subtype of '{cut100 (N.tpName (N.dType d) s)}' but received '{cut100 (N.tpName t s)}'" else
      op (N.newCMethod (N.dMethod d) t (if (N.dMethod d).flags &&& 0x200 ≠ 0 then some (N.dType d) else none))) s y := fun t => by
    refine if_iff gives_fail (if_iff gives_fail ?_)
    by_cases h : (N.dMethod d).flags &&& 0x200 ≠ 0
    · rw [ite_eq_left h]; exact Iff.trans ⟨fun l => l.1 h, fun l => ⟨fun _ => l, fun q => absurd h q⟩⟩ out_one
    · rw [ite_eq_right h]; exact Iff.trans ⟨fun l => l.2 h, fun l => ⟨fun q => absurd q h, fun _ => l⟩⟩ out_one
  unfold ClassGetAt
  cases type with
  | some t => exact Iff.trans ⟨fun l => l.2 t (.inl rfl), fun l => ⟨nofun, fun t' e => by rcases e with e | ⟨e, _⟩ <;> cases e; exact l⟩⟩ (step t)
  | none => cases obj with
    | none => exact Iff.trans ⟨fun l => l.1 rfl rfl, fun l => ⟨fun _ _ => l, fun t e => by rcases e with e | ⟨_, o, e, _⟩ <;> cases e⟩⟩ gives_fail
    | some o => exact Iff.trans ⟨fun l => l.2 _ (.inr ⟨rfl, o, rfl, rfl⟩), fun l => ⟨nofun, fun t e => by rcases e with e | ⟨_, o', e, q⟩ <;> cases e; subst q; exact l⟩⟩ (step (N.typeOf o s))
theorem noGet_iff {N : DsEnv O E S} {d : O} {s} {y : Res E S β} : y = (.error (.new "AttributeError" s!"attribute '{shown N (descrName_ N d)}' of '{cut100 (N.tpName (N.dType d) s)}' objects is not readable"), s) ↔
    Gives (withS fun s => fail "AttributeError" s!"attribute '{shown N (descrName_ N d)}' of '{cut100 (N.tpName (N.dType d) s)}' objects is not readable") s y := gives_fail
theorem noSet_iff {N : DsEnv O E S} {d : O} {s} {y : Res E S β} : y = (.error (.new "AttributeError" s!"attribute '{shown N (descrName_ N d)}' of '{cut100 (N.tpName (N.dType d) s)}' objects is not writable"), s) ↔
    Gives (withS fun s => fail "AttributeError" s!"attribute '{shown N (descrName_ N d)}' of '{cut100 (N.tpName (N.dType d) s)}' objects is not writable") s y := gives_fail
theorem getLaws : GetLaws := fun O E S _ N s d x v kind obj type hv => by
  have hv := shown_iff.1 hv; subst hv
  exact
  { name := by
      show (∀ n t, _ → _ → descrName_ N d = some n) ∧ (_ → descrName_ N d = none)
      unfold descrName_; cases N.dName d with
      | none => exact ⟨nofun, fun _ => rfl⟩
      | some n => refine ⟨fun n' t e h => ?_, fun h => ?_⟩
                  · cases e; simp [h]
                  · simp [h n rfl]
    descrRepr := fun _ => repr_iff
    repr1 := fun _ => repr_iff
    repr2 := fun _ => repr_iff
    repr3 := fun _ => repr_iff
    repr4 := fun _ => repr_iff
    classmethodGet := fun _ => classGet_iff
    memberGet := fun _ => opt_iff gives_pure fun _ => applies_iff (by rw [ite_bind]; exact if_iff (ask_iff fun _ _ => out_one) (out_one.trans pure_bind_iff.symm))
    getsetGet := fun _ => opt_iff gives_pure fun _ => applies_iff (by
      cases (N.dGetset d).get with
      | none => exact Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨nofun, fun _ => l⟩⟩ noGet_iff
      | some f => exact Iff.trans ⟨fun l => l.1 f rfl, fun l => ⟨fun _ e => by cases e; exact l, nofun⟩⟩ out_one)
    setCheck := fun _ => if_iff gives_fail gives_pure
    memberSet := fun _ => setCheck_iff out_one
    getsetSet := fun _ => setCheck_iff (by
      cases (N.dGetset d).set with
      | none => exact Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨nofun, fun _ => l⟩⟩ noSet_iff
      | some f => exact Iff.trans ⟨fun l => l.1 f rfl, fun l => ⟨fun _ e => by cases e; exact l, nofun⟩⟩ out_one) }

/-! ### Calls -/
/-- What comes first in a call of a method descriptor: there has to be an object, its type has to fit, and there may be no keyword; then K. -/
def CallAt (N : DsEnv O E S) (f : O) (v : String) (args : List O) (kw : Option (List (O × O))) (s : S) (y : Res E S β) (K : O → List O → Prop) : Prop :=
  (args = [] → Ask (N.functionStr f s) y fun t s => y = (.error (.new "TypeError" s!"unbound method {t} needs an argument"), s)) ∧
  ∀ self rest, args = self :: rest → AppliesAt N f v self s y
    ((¬(kw = none ∨ kw = some []) → Ask (N.functionStr f s) y fun t s => y = (.error (.new "TypeError" s!"{t} takes no keyword arguments"), s)) ∧ (kw = none ∨ kw = some [] → K self rest))
/-- No call from here on that is nested too deeply; then the C function is called. -/
def EnterAt (N : DsEnv O E S) (s : S) (y : Res E S β) (r : Op E S β) : Prop := Ask (N.enter s) y fun _ s => Out (r s) y id
/-- The C function of a slot wrapper gets the keywords, or refuses any. -/
def RawAt (N : DsEnv O E S) (d self : O) (args : List O) (kwds : Option O) (s : S) (y : Res E S O) : Prop :=
  ((N.dBase d).flags &&& 1 ≠ 0 → Out (N.callWrapKw (N.dBase d).wrapper self args (N.dWrapped d) kwds s) y id) ∧ (¬(N.dBase d).flags &&& 1 ≠ 0 →
    ((∃ k, kwds = some k ∧ (N.isDict k = false ∨ N.dictLen k s ≠ 0)) → y = (.error (.new "TypeError" s!"wrapper {(N.dBase d).name}() takes no keyword arguments"), s)) ∧
    ((∀ k, kwds = some k → N.isDict k = true ∧ N.dictLen k s = 0) → Out (N.callWrap (N.dBase d).wrapper self args (N.dWrapped d) s) y id))
structure CallFns where
  checkArgs : ∀ {O E S : Type}, DsEnv O E S → O → List O → Option (List (O × O)) → L E S Unit
  enterCall : ∀ {O E S : Type}, DsEnv O E S → O → L E S Nat
  callVarargs : ∀ {O E S : Type}, DsEnv O E S → O → List O → Option (List (O × O)) → L E S O
  callVarargsKw : ∀ {O E S : Type}, DsEnv O E S → O → List O → Option (List (O × O)) → L E S O
  callMethodKw : ∀ {O E S : Type}, DsEnv O E S → O → List O → Option (List (O × O)) → L E S O
  callFast : ∀ {O E S : Type}, DsEnv O E S → O → List O → Option (List (O × O)) → L E S O
  callFastKw : ∀ {O E S : Type}, DsEnv O E S → O → List O → Option (List (O × O)) → L E S O
  callNoargs : ∀ {O E S : Type}, DsEnv O E S → O → List O → Option (List (O × O)) → L E S O
  callO : ∀ {O E S : Type}, DsEnv O E S → O → List O → Option (List (O × O)) → L E S O
  classmethodCall : ∀ {O E S : Type}, DsEnv O E S → O → List O → Option O → L E S O
  rawCall : ∀ {O E S : Type}, DsEnv O E S → O → O → List O → Option O → L E S O
  wrapperdescrCall : ∀ {O E S : Type}, DsEnv O E S → O → List O → Option O → L E S O
  wrapperCall : ∀ {O E S : Type}, DsEnv O E S → O → List O → Option O → L E S O
def callFns : CallFns := ⟨checkArgs_, enterCall_, callVarargs_, callVarargsKw_, callMethodKw_, callFast_, callFastKw_, callNoargs_, callO_, classmethodCall_, rawCall_, wrapperdescrCall_, wrapperCall_⟩

structure CallsAt (F : CallFns) {O E S : Type} (N : DsEnv O E S) (s : S) (d x w : O) (v : String) (args : List O) (kw : Option (List (O × O))) (kwds : Option O) : Prop where
  checkArgs : ∀ y, CallAt N d v args kw s y (fun _ _ => y = (.ok (), s)) ↔ Gives (F.checkArgs N d args kw) s y
  enterCall : ∀ y, Out (N.enter s) y (fun _ => (N.dMethod d).meth) ↔ Gives (F.enterCall N d) s y
  callVarargs : ∀ y, CallAt N d v args kw s y (fun self rest => EnterAt N s y (N.callVar (N.dMethod d).meth self rest)) ↔ Gives (F.callVarargs N d args kw) s y
  /-- No keywords are NULL and not an empty dict. -/
  callVarargsKw : ∀ y, CallAt N d v args none s y (fun self rest => (kw = none ∨ kw = some [] → EnterAt N s y (N.callVarKw (N.dMethod d).meth self rest none)) ∧
    (¬(kw = none ∨ kw = some []) → EnterAt N s y (N.callVarKw (N.dMethod d).meth self rest kw))) ↔ Gives (F.callVarargsKw N d args kw) s y
  callMethodKw : ∀ y, CallAt N d v args none s y (fun self rest => EnterAt N s y (N.callMethod (N.dMethod d).meth self (N.dType d) rest kw)) ↔ Gives (F.callMethodKw N d args kw) s y
  callFast : ∀ y, CallAt N d v args kw s y (fun self rest => EnterAt N s y (N.callFast (N.dMethod d).meth self rest)) ↔ Gives (F.callFast N d args kw) s y
  callFastKw : ∀ y, CallAt N d v args none s y (fun self rest => EnterAt N s y (N.callFastKw (N.dMethod d).meth self rest kw)) ↔ Gives (F.callFastKw N d args kw) s y
  callNoargs : ∀ y, CallAt N d v args kw s y (fun self rest => (rest ≠ [] → Ask (N.functionStr d s) y fun t s => y = (.error (.new "TypeError" s!"{t} takes no arguments ({rest.length} given)"), s)) ∧
    (rest = [] → EnterAt N s y (N.callOne (N.dMethod d).meth self none))) ↔ Gives (F.callNoargs N d args kw) s y
  callO : ∀ y, CallAt N d v args kw s y (fun self rest => (rest.length ≠ 1 → Ask (N.functionStr d s) y fun t s => y = (.error (.new "TypeError" s!"{t} takes exactly one argument ({rest.length} given)"), s)) ∧
    (∀ a, rest = [a] → EnterAt N s y (N.callOne (N.dMethod d).meth self (some a)))) ↔ Gives (F.callO N d args kw) s y
  /-- The method is bound to the first argument, which has to be a class, and then called with the others. -/
  classmethodCall : ∀ y, ((args = [] → y = (.error (.new "TypeError" s!"descriptor '{v}' of '{cut100 (N.tpName (N.dType d) s)}' object needs an argument"), s)) ∧
    ∀ self rest, args = self :: rest → Behind (ClassGetAt N d v none (some self) s) y fun bound s => Out (N.callObj bound rest kwds s) y id) ↔ Gives (F.classmethodCall N d args kwds) s y
  rawCall : ∀ y, RawAt N d x args kwds s y ↔ Gives (F.rawCall N d x args kwds) s y
  wrapperdescrCall : ∀ y, ((args = [] → y = (.error (.new "TypeError" s!"descriptor '{v}' of '{cut100 (N.tpName (N.dType d) s)}' object needs an argument"), s)) ∧
    ∀ self rest, args = self :: rest →
      (¬N.isSubtype (N.typeOf self s) (N.dType d) s = true → y = (.error (.new "TypeError" s!"descriptor '{v}' requires a '{cut100 (N.tpName (N.dType d) s)}' object but received a '{cut100 (N.tpName (N.typeOf self s) s)}'"), s)) ∧
      (¬¬N.isSubtype (N.typeOf self s) (N.dType d) s = true → RawAt N d self rest kwds s y)) ↔ Gives (F.wrapperdescrCall N d args kwds) s y
  wrapperCall : ∀ y, RawAt N (N.wDescr w) (N.wSelf w) args kwds s y ↔ Gives (F.wrapperCall N w args kwds) s y
def CallLaw (F : CallFns) : Prop := ∀ (O E S : Type) (N : DsEnv O E S) s d x w v args kw kwds, Shown N d v → CallsAt F N s d x w v args kw kwds
def CallLaws : Prop := CallLaw callFns

theorem nokw_iff {kw : Option (List (O × O))} : (kw.getD []).length ≠ 0 ↔ ¬(kw = none ∨ kw = some []) := by
  cases kw with | none => simp | some l => cases l <;> simp
theorem call_iff {N : DsEnv O E S} {f : O} {args : List O} {kw : Option (List (O × O))} {s y} {K : O → List O → Prop} {k : O → List O → L E S β} (h : ∀ self rest, args = self :: rest → (K self rest ↔ Gives (k self rest) s y)) :
    CallAt N f (shown N (descrName_ N f)) args kw s y K ↔ Gives (checkArgs_ N f args kw >>= fun _ => split args k) s y := by
  unfold CallAt checkArgs_
  match args with
  | [] =>
    rw [bind_bind]
    exact Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, nofun⟩⟩ (ask_iff fun _ _ => fail_bind)
  | self :: rest =>
    rw [bind_bind]
    refine Iff.trans ⟨fun l => l.2 self rest rfl, fun l => ⟨nofun, fun _ _ e => by cases e; exact l⟩⟩ (applies_iff ?_)
    rw [ite_bind, ← nokw_iff]
    refine Iff.trans (and_congr Iff.rfl ?_) (if_iff (B := K self rest) (by rw [bind_bind]; exact ask_iff fun _ _ => fail_bind) ((h self rest rfl).trans (pure_bind_iff (a := ()) (k := fun _ => split (self :: rest) k)).symm))
    rw [nokw_iff, Classical.not_not]
theorem enter_iff {N : DsEnv O E S} {f : O} {r : Nat → Op E S β} {s y} : EnterAt N s y (r (N.dMethod f).meth) ↔ Gives (enterCall_ N f >>= fun m => op (r m)) s y := by
  unfold enterCall_; rw [bind_bind]; exact ask_iff fun _ _ => out_one.trans pure_bind_iff.symm
theorem raw_iff {N : DsEnv O E S} {d self : O} {args : List O} {kwds : Option O} {s y} : RawAt N d self args kwds s y ↔ Gives (rawCall_ N d self args kwds) s y := by
  refine if_iff out_one ?_
  rw [withS_iff]
  cases kwds with
  | none => exact Iff.trans ⟨fun l => l.2 nofun, fun l => ⟨fun ⟨_, e, _⟩ => by (cases e), fun _ => l⟩⟩ out_one
  | some k =>
    refine Iff.trans ?_ (if_iff gives_fail out_one)
    refine and_congr ⟨fun l q => l ⟨k, rfl, by simpa using q⟩, fun l ⟨k', e, q⟩ => by cases e; exact l (by simpa using q)⟩ ⟨fun l q => l fun k' e => by cases e; simpa using q, fun l q => l (by simpa using q k rfl)⟩
theorem callLaws : CallLaws := fun O E S N s d x w v args kw kwds hv => by
  have hv := shown_iff.1 hv; subst hv
  exact
  { checkArgs := fun y => by
      show _ ↔ Gives (checkArgs_ N d args kw) s y
      unfold CallAt checkArgs_
      match args with
      | [] => exact Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, nofun⟩⟩ (ask_iff fun _ _ => gives_fail)
      | self :: rest =>
        refine Iff.trans ⟨fun l => l.2 self rest rfl, fun l => ⟨nofun, fun _ _ e => by cases e; exact l⟩⟩ (applies_iff ?_)
        rw [← nokw_iff]
        refine Iff.trans (and_congr Iff.rfl ?_) (if_iff (ask_iff fun _ _ => gives_fail) gives_pure)
        rw [nokw_iff, Classical.not_not]
    enterCall := fun _ => out_bind
    callVarargs := fun _ => call_iff fun self rest _ => enter_iff (r := fun m => N.callVar m self rest)
    callVarargsKw := fun y => call_iff fun self rest _ => by
      have h : (kw.getD []).length > 0 ↔ ¬(kw = none ∨ kw = some []) := by rw [← nokw_iff]; omega
      by_cases g : kw = none ∨ kw = some []
      · rw [ite_eq_right (fun q => h.1 q g)]; exact Iff.trans ⟨fun l => l.1 g, fun l => ⟨fun _ => l, fun q => absurd g q⟩⟩ (enter_iff (r := fun m => N.callVarKw m self rest none))
      · rw [ite_eq_left (h.2 g)]
        obtain ⟨l0, rfl⟩ := Option.ne_none_iff_exists'.1 fun q => g (.inl q)
        exact Iff.trans ⟨fun l => l.2 g, fun l => ⟨fun q => absurd q g, fun _ => l⟩⟩ (enter_iff (r := fun m => N.callVarKw m self rest (some l0)))
    callMethodKw := fun _ => call_iff fun self rest _ => enter_iff (r := fun m => N.callMethod m self (N.dType d) rest kw)
    callFast := fun _ => call_iff fun self rest _ => enter_iff (r := fun m => N.callFast m self rest)
    callFastKw := fun _ => call_iff fun self rest _ => enter_iff (r := fun m => N.callFastKw m self rest kw)
    callNoargs := fun y => call_iff fun self rest e => by
      subst e
      refine Iff.trans ?_ (if_iff (A := Ask (N.functionStr d s) y fun t s => y = (.error (.new "TypeError" s!"{t} takes no arguments ({rest.length} given)"), s)) (ask_iff fun _ _ => gives_fail) (enter_iff (r := fun m => N.callOne m self none)))
      cases rest <;> simp
    callO := fun y => call_iff fun self rest e => by
      subst e
      match rest with
      | [a] => exact Iff.trans ⟨fun l => l.2 a rfl, fun l => ⟨fun q => absurd rfl q, fun _ e => by cases e; exact l⟩⟩ (enter_iff (r := fun m => N.callOne m self (some a)))
      | [] => exact Iff.trans ⟨fun l => l.1 (by simp), fun l => ⟨fun _ => l, nofun⟩⟩ (ask_iff fun _ _ => gives_fail)
      | _ :: _ :: _ => exact Iff.trans ⟨fun l => l.1 (by simp), fun l => ⟨fun _ => l, nofun⟩⟩ (ask_iff fun _ _ => gives_fail)
    classmethodCall := fun y => by
      match args with
      | [] => exact Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, nofun⟩⟩ gives_fail
      | self :: rest => exact Iff.trans ⟨fun l => l.2 self rest rfl, fun l => ⟨nofun, fun _ _ e => by cases e; exact l⟩⟩ (behind_iff (fun _ => classGet_iff) fun _ _ => out_one)
    rawCall := fun _ => raw_iff
    wrapperdescrCall := fun y => by
      match args with
      | [] => exact Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, nofun⟩⟩ gives_fail
      | self :: rest => exact Iff.trans ⟨fun l => l.2 self rest rfl, fun l => ⟨nofun, fun _ _ e => by cases e; exact l⟩⟩ (if_iff gives_fail raw_iff)
    wrapperCall := fun _ => raw_iff }

/-! ### Attributes -/
/-- 'T.name', with T the text of `__qualname__` of the class; both have to be a str. The new str is the answer. -/
def CalcAt (N : DsEnv O E S) (d : O) (s : S) (y : Res E S O) : Prop :=
  ((∀ n, N.dName d = some n → N.chars n = none) → y = (.error (.new "TypeError" "<descriptor>.__name__ is not a unicode object"), s)) ∧
  ∀ n t, N.dName d = some n → N.chars n = some t → Ask (N.getAttr (N.dType d) "__qualname__" s) y fun q s =>
    (N.chars q = none → y = (.error (.new "TypeError" "<descriptor>.__objclass__.__qualname__ is not a unicode object"), s)) ∧
    (N.chars q ≠ none → Ask (N.str q s) y fun a s => Ask (N.str n s) y fun b s => y = (.ok (N.newStr s!"{a}.{b}" s).1, (N.newStr s!"{a}.{b}" s).2))
/-- The stored one, or a new one, which is stored; after an exception nothing is stored, not even what was stored in the meantime. -/
def QualAt (N : DsEnv O E S) (d : O) (s : S) (y : Res E S O) : Prop :=
  (∀ q, N.qual d s = some q → y = (.ok q, s)) ∧ (N.qual d s = none → ∃ r s', CalcAt N d s (r, s') ∧ (∀ q, r = .ok q → y = (.ok q, N.setQual d (some q) s')) ∧ (∀ e, r = .error e → y = (.error e, N.setQual d none s')))
/-- None for no doc, else a new str of it -/
def DocOf (N : DsEnv O E S) (doc : Option String) (s : S) (y : Res E S O) : Prop := Opt doc (y = (.ok N.none, s)) fun t => Out (N.fromC t s) y id
structure AttrFns where
  methodDoc : ∀ {O E S : Type}, DsEnv O E S → O → L E S O
  methodSignature : ∀ {O E S : Type}, DsEnv O E S → O → L E S O
  memberDoc : ∀ {O E S : Type}, DsEnv O E S → O → L E S O
  getsetDoc : ∀ {O E S : Type}, DsEnv O E S → O → L E S O
  wrapperdescrDoc : ∀ {O E S : Type}, DsEnv O E S → O → L E S O
  wrapperdescrSignature : ∀ {O E S : Type}, DsEnv O E S → O → L E S O
  calcQualname : ∀ {O E S : Type}, DsEnv O E S → O → L E S O
  qualname : ∀ {O E S : Type}, DsEnv O E S → O → L E S O
  wrapperObjclass : ∀ {O E S : Type}, DsEnv O E S → O → L E S O
  wrapperName : ∀ {O E S : Type}, DsEnv O E S → O → L E S O
  wrapperDoc : ∀ {O E S : Type}, DsEnv O E S → O → L E S O
  wrapperSignature : ∀ {O E S : Type}, DsEnv O E S → O → L E S O
  wrapperQualname : ∀ {O E S : Type}, DsEnv O E S → O → L E S O
  wrapperRepr : ∀ {O E S : Type}, DsEnv O E S → O → L E S String
def attrFns : AttrFns := ⟨methodDoc_, methodSignature_, memberDoc_, getsetDoc_, wrapperdescrDoc_, wrapperdescrSignature_, calcQualname_, qualname_, wrapperObjclass_, wrapperName_, wrapperDoc_, wrapperSignature_, wrapperQualname_, wrapperRepr_⟩

structure AttrAt (F : AttrFns) {O E S : Type} (N : DsEnv O E S) (s : S) (d w : O) : Prop where
  methodDoc : ∀ y, Out (N.internalDoc (N.dMethod d).name (N.dMethod d).doc s) y id ↔ Gives (F.methodDoc N d) s y
  methodSignature : ∀ y, Out (N.textSignature (N.dMethod d).name (N.dMethod d).doc (N.dMethod d).flags s) y id ↔ Gives (F.methodSignature N d) s y
  memberDoc : ∀ y, DocOf N (N.dMember d).doc s y ↔ Gives (F.memberDoc N d) s y
  getsetDoc : ∀ y, DocOf N (N.dGetset d).doc s y ↔ Gives (F.getsetDoc N d) s y
  wrapperdescrDoc : ∀ y, Out (N.internalDoc (N.dBase d).name (N.dBase d).doc s) y id ↔ Gives (F.wrapperdescrDoc N d) s y
  wrapperdescrSignature : ∀ y, Out (N.textSignature (N.dBase d).name (N.dBase d).doc 0 s) y id ↔ Gives (F.wrapperdescrSignature N d) s y
  calcQualname : ∀ y, CalcAt N d s y ↔ Gives (F.calcQualname N d) s y
  qualname : ∀ y, QualAt N d s y ↔ Gives (F.qualname N d) s y
  wrapperRepr : ∀ y, y = (.ok s!"<method-wrapper '{(N.dBase (N.wDescr w)).name}' of {N.tpName (N.typeOf (N.wSelf w) s) s} object at 0x{String.ofList (Nat.toDigits 16 (N.address (N.wSelf w)))}>", s) ↔ Gives (F.wrapperRepr N w) s y
  wrapperObjclass : ∀ y, y = (.ok (N.dType (N.wDescr w)), s) ↔ Gives (F.wrapperObjclass N w) s y
  wrapperName : ∀ y, Out (N.fromC (N.dBase (N.wDescr w)).name s) y id ↔ Gives (F.wrapperName N w) s y
  wrapperDoc : ∀ y, Out (N.internalDoc (N.dBase (N.wDescr w)).name (N.dBase (N.wDescr w)).doc s) y id ↔ Gives (F.wrapperDoc N w) s y
  wrapperSignature : ∀ y, Out (N.textSignature (N.dBase (N.wDescr w)).name (N.dBase (N.wDescr w)).doc 0 s) y id ↔ Gives (F.wrapperSignature N w) s y
  wrapperQualname : ∀ y, QualAt N (N.wDescr w) s y ↔ Gives (F.wrapperQualname N w) s y
def AttrLaw (F : AttrFns) : Prop := ∀ (O E S : Type) (N : DsEnv O E S) s d w, AttrAt F N s d w
def AttrLaws : Prop := AttrLaw attrFns

theorem docOf_iff {N : DsEnv O E S} {doc : Option String} {s y} : DocOf N doc s y ↔ Gives (match doc with | none => return N.none | some t => op (N.fromC t)) s y := by
  unfold DocOf; cases doc with
  | none => exact Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, nofun⟩⟩ gives_pure
  | some t => exact Iff.trans ⟨fun l => l.2 t rfl, fun l => ⟨nofun, fun _ e => by cases e; exact l⟩⟩ out_one
theorem calc_iff {N : DsEnv O E S} {d : O} {s y} : CalcAt N d s y ↔ Gives (calcQualname_ N d) s y := by
  unfold CalcAt calcQualname_
  cases N.dName d with
  | none => exact Iff.trans ⟨fun l => l.1 nofun, fun l => ⟨fun _ => l, nofun⟩⟩ gives_fail
  | some n =>
    dsimp only
    cases h : N.chars n with
    | none => rw [ite_eq_left (by simp)]; exact Iff.trans ⟨fun l => l.1 (fun _ e => by cases e; exact h), fun l => ⟨fun _ => l, fun n' t e g => by cases e; rw [h] at g; cases g⟩⟩ gives_fail
    | some t =>
      rw [ite_eq_right (by simp)]
      refine Iff.trans ⟨fun l => l.2 n t rfl h, fun l => ⟨fun g => (by have := g n rfl; rw [h] at this; cases this), fun _ _ e _ => (by cases e; exact l)⟩⟩ (ask_iff fun q s => ?_)
      refine Iff.trans ?_ (if_iff gives_fail (ask_iff fun a _ => ask_iff fun b _ => make_last (f := N.newStr s!"{a}.{b}")))
      cases N.chars q <;> simp
theorem always_iff {m : L E S α} {f : Except (Exc E) α → S → S} {s y} : (∃ r s', Gives m s (r, s') ∧ y = (r, f r s')) ↔ Gives (always m f) s y := by
  constructor
  · rintro ⟨r, s', ⟨n, h⟩, rfl⟩; exact ⟨n, show (m.run n s).map _ = _ by rw [h]; rfl⟩
  · rintro ⟨n, h⟩
    have h : (m.run n s).map _ = some y := h
    rcases hm : m.run n s with _ | ⟨r, s'⟩ <;> rw [hm] at h
    · cases h
    · exact ⟨r, s', ⟨n, hm⟩, (Option.some.inj h).symm⟩
theorem qual_iff {N : DsEnv O E S} {d : O} {s y} : QualAt N d s y ↔ Gives (qualname_ N d) s y := by
  refine opt_out' (Iff.trans ?_ always_iff) fun _ => gives_pure
  refine exists_congr fun r => exists_congr fun s' => and_congr calc_iff ?_
  cases r with
  | error e => exact ⟨fun l => l.2 e rfl, fun l => ⟨nofun, fun _ e => by cases e; exact l⟩⟩
  | ok q => exact ⟨fun l => l.1 q rfl, fun l => ⟨fun _ e => by cases e; exact l, nofun⟩⟩
theorem attrLaws : AttrLaws := fun O E S N s d w =>
  { methodDoc := fun _ => out_one
    methodSignature := fun _ => out_one
    memberDoc := fun _ => docOf_iff
    getsetDoc := fun _ => docOf_iff
    wrapperdescrDoc := fun _ => out_one
    wrapperdescrSignature := fun _ => out_one
    calcQualname := fun _ => calc_iff
    qualname := fun _ => qual_iff
    wrapperRepr := fun y => by
      refine Iff.trans ?_ (gives_pure (a := s!"<method-wrapper '{(N.dBase (N.wDescr w)).name}' of {N.tpName (N.typeOf (N.wSelf w) s) s} object at {hexOf (N.address (N.wSelf w))}>"))
      have e : ∀ x : String, " object at 0x" ++ x = " object at " ++ ("0x" ++ x) := by intro x; rw [← String.append_assoc]; exact congrArg (· ++ x) (by decide)
      simp [hexOf, toStr, e, String.append_assoc]
    wrapperObjclass := fun _ => gives_pure
    wrapperName := fun _ => out_one
    wrapperDoc := fun _ => out_one
    wrapperSignature := fun _ => out_one
    wrapperQualname := fun _ => qual_iff }

/-! ### New descriptors -/
/-- The flags of the seven calling conventions: METH_VARARGS 1, METH_KEYWORDS 2, METH_NOARGS 4, METH_O 8, METH_FASTCALL 0x80, METH_METHOD 0x200 -/
def flagsOf : Conv → Nat
  | .varargs => 1
  | .varargsKw => 1 + 2
  | .fast => 0x80
  | .fastKw => 0x80 + 2
  | .noargs => 4
  | .one => 8
  | .method => 0x200 + 0x80 + 2
/-- The name is made a str, and a new descriptor has it, the class and the body. -/
def BuildAt (N : DsEnv O E S) (body : Body) (type : O) (name : String) (s : S) (y : Res E S O) : Prop :=
  Ask (N.intern name s) y fun n s => y = (.ok (N.newDescr body type n s).1, (N.newDescr body type n s).2)
structure NewFns where
  descrNew : ∀ {O E S : Type}, DsEnv O E S → Body → O → String → L E S O
  newMethod : ∀ {O E S : Type}, DsEnv O E S → O → MethodDef → L E S O
  newClassMethod : ∀ {O E S : Type}, DsEnv O E S → O → MethodDef → L E S O
  newMember : ∀ {O E S : Type}, DsEnv O E S → O → MemberDef → L E S O
  newGetSet : ∀ {O E S : Type}, DsEnv O E S → O → GetSetDef → L E S O
  newWrapperDescr : ∀ {O E S : Type}, DsEnv O E S → O → WrapperBase → Nat → L E S O
  isData : ∀ {O E S : Type}, DsEnv O E S → O → L E S Bool
  wrapperNew : ∀ {O E S : Type}, DsEnv O E S → O → O → L E S O
def newFns : NewFns := ⟨descrNew_, newMethod_, newClassMethod_, newMember_, newGetSet_, newWrapperDescr_, isData_, wrapperNew_⟩

structure NewsAt (F : NewFns) {O E S : Type} (N : DsEnv O E S) (s : S) (t x : O) (body : Body) (name : String) (m : MethodDef) (b : MemberDef) (g : GetSetDef) (w : WrapperBase) (p : Nat) : Prop where
  descrNew : ∀ y, BuildAt N body t name s y ↔ Gives (F.descrNew N body t name) s y
  /-- The other bits (METH_CLASS, METH_STATIC, METH_COEXIST and the rest) do not count. -/
  newMethod : ∀ y, ((∀ c, m.flags &&& 0x28F = flagsOf c → BuildAt N (.method m c) t m.name s y) ∧
    ((∀ c, m.flags &&& 0x28F ≠ flagsOf c) → y = (.error (.new "SystemError" s!"{m.name}() method: bad call flags"), s))) ↔ Gives (F.newMethod N t m) s y
  newClassMethod : ∀ y, BuildAt N (.classMethod m) t m.name s y ↔ Gives (F.newClassMethod N t m) s y
  newMember : ∀ y, ((b.flags &&& 8 ≠ 0 → y = (.error (.new "SystemError" "PyDescr_NewMember used with Py_RELATIVE_OFFSET"), s)) ∧ (¬b.flags &&& 8 ≠ 0 → BuildAt N (.member b) t b.name s y)) ↔ Gives (F.newMember N t b) s y
  newGetSet : ∀ y, BuildAt N (.getset g) t g.name s y ↔ Gives (F.newGetSet N t g) s y
  newWrapperDescr : ∀ y, BuildAt N (.wrapper w p) t w.name s y ↔ Gives (F.newWrapperDescr N t w p) s y
  isData : ∀ y, y = (.ok (N.hasSet (N.typeOf x s) s), s) ↔ Gives (F.isData N x) s y
  wrapperNew : ∀ y, y = (.ok (N.newWrapper t x s).1, (N.newWrapper t x s).2) ↔ Gives (F.wrapperNew N t x) s y
def NewLaw (F : NewFns) : Prop := ∀ (O E S : Type) (N : DsEnv O E S) s t x body name m b g w p, NewsAt F N s t x body name m b g w p
def NewLaws : Prop := NewLaw newFns
theorem build_iff {N : DsEnv O E S} {body : Body} {type : O} {name : String} {s y} : BuildAt N body type name s y ↔ Gives (descrNew_ N body type name) s y := ask_iff fun _ _ => make_last
theorem newMethod_iff {N : DsEnv O E S} {t : O} {m : MethodDef} {s y} : ((∀ c, m.flags &&& 0x28F = flagsOf c → BuildAt N (.method m c) t m.name s y) ∧
    ((∀ c, m.flags &&& 0x28F ≠ flagsOf c) → y = (.error (.new "SystemError" s!"{m.name}() method: bad call flags"), s))) ↔ Gives (newMethod_ N t m) s y := by
  unfold newMethod_
  have e : (1 ||| 0x80 ||| 4 ||| 8 ||| 2 ||| 0x200 : Nat) = 0x28F := by decide
  rw [e]
  generalize m.flags &&& 0x28F = f
  have inj : ∀ c c', flagsOf c = flagsOf c' → c = c' := by intro c c'; cases c <;> cases c' <;> decide
  have one : ∀ c, ((∀ c', flagsOf c = flagsOf c' → BuildAt N (.method m c') t m.name s y) ∧ ((∀ c', flagsOf c ≠ flagsOf c') → y = (.error (.new "SystemError" s!"{m.name}() method: bad call flags"), s))) ↔ Gives (descrNew_ N (.method m c) t m.name) s y := fun c =>
    Iff.trans ⟨fun l => l.1 c rfl, fun l => ⟨fun c' e => by cases inj _ _ e; exact l, fun q => absurd rfl (q c)⟩⟩ build_iff
  by_cases h1 : f = flagsOf .varargs
  · subst h1; exact one .varargs
  by_cases h2 : f = flagsOf .varargsKw
  · subst h2; exact one .varargsKw
  by_cases h3 : f = flagsOf .fast
  · subst h3; exact one .fast
  by_cases h4 : f = flagsOf .fastKw
  · subst h4; exact one .fastKw
  by_cases h5 : f = flagsOf .noargs
  · subst h5; exact one .noargs
  by_cases h6 : f = flagsOf .one
  · subst h6; exact one .one
  by_cases h7 : f = flagsOf .method
  · subst h7; exact one .method
  have no : ∀ c, f ≠ flagsOf c := by intro c; cases c <;> assumption
  have nul : convOf f = none := by
    unfold convOf; split
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd rfl h3
    · exact absurd rfl h4
    · exact absurd rfl h5
    · exact absurd rfl h6
    · exact absurd rfl h7
    · rfl
  rw [nul]; exact Iff.trans ⟨fun l => l.2 no, fun l => ⟨fun c e => absurd e (no c), fun _ => l⟩⟩ gives_fail
theorem newLaws : NewLaws := fun O E S N s t x body name m b g w p =>
  { descrNew := fun _ => build_iff
    newMethod := fun _ => newMethod_iff
    newClassMethod := fun _ => build_iff
    newMember := fun _ => if_iff gives_fail build_iff
    newGetSet := fun _ => build_iff
    newWrapperDescr := fun _ => build_iff
    isData := fun _ => gives_pure
    wrapperNew := fun _ => make_last }
end PyLean.CoreLibs.Dsc
