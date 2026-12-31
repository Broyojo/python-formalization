import PyLean.CoreLibs.Oat.Model

/-! What each of these functions of Objects/object.c gives, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Oat

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Gal (Made)
open PyLean.CoreLibs.Cll (cut)
open PyLean.CoreLibs.Osv (codes)

structure Fns where
  getString : ∀ {O E S : Type}, World O E S → O → List Nat → L E S O
  hasStringE : ∀ {O E S : Type}, World O E S → O → List Nat → L E S Bool
  hasString : ∀ {O E S : Type}, World O E S → O → List Nat → L E S Bool
  setString : ∀ {O E S : Type}, World O E S → O → List Nat → Option O → L E S Unit
  delString : ∀ {O E S : Type}, World O E S → O → List Nat → L E S Unit
  getId : ∀ {O E S : Type}, World O E S → O → List Nat → L E S O
  context : ∀ {O E S : Type}, World O E S → O → O → E → L E S (Bool × E)
  getStackRef : ∀ {O E S : Type}, World O E S → O → O → L E S O
  optString : ∀ {O E S : Type}, World O E S → O → List Nat → L E S (Option O)
  hasE : ∀ {O E S : Type}, World O E S → O → O → L E S Bool
  has : ∀ {O E S : Type}, World O E S → O → O → L E S Bool
  set : ∀ {O E S : Type}, World O E S → O → O → Option O → L E S Unit
  del : ∀ {O E S : Type}, World O E S → O → O → L E S Unit
  dictPtr : ∀ {O E S : Type}, World O E S → O → S → Option Int
  genericGet : ∀ {O E S : Type}, World O E S → O → O → L E S O
  genericSetDict : ∀ {O E S : Type}, World O E S → O → O → Option O → Option O → L E S Unit
  genericSet : ∀ {O E S : Type}, World O E S → O → O → Option O → L E S Unit
  setDict : ∀ {O E S : Type}, World O E S → O → Option O → Option O → L E S Unit
  weakPtr : ∀ {O E S : Type}, World O E S → O → S → Int
def fns : Fns where
  getString := getString_
  hasStringE := hasStringE_
  hasString := hasString_
  setString := setString_
  delString := delString_
  getId := getId_
  context := context_
  getStackRef := getStackRef_
  optString := optString_
  hasE := hasE_
  has := has_
  set := set_
  del := del_
  dictPtr := dictPtr_
  genericGet := genericGet_
  genericSetDict := genericSetDict_
  genericSet := genericSet_
  setDict := setDict_
  weakPtr := weakPtr_

section
variable {O E S α β : Type}
/-- A new exception of the class c with the text m -/
def Raised (W : World O E S) (c : String) (m : List Nat) (s : S) (y : Res E S β) : Prop := Made (W.newExc c m s) fun e s => y = (.error (.out e), s)
/-- An AttributeError that has neither name nor obj gets both, first the name; an exception of this comes in its place, and the rest is left. Each other exception stays as it is. -/
def ContextAt (W : World O E S) (v name : O) (e : E) (s : S) (K : Bool → E → S → Prop) : Prop :=
  (W.attrErr e s = false ∨ W.errName e s ≠ none ∨ W.errObj e s ≠ none → K false e s) ∧
  (W.attrErr e s = true → W.errName e s = none → W.errObj e s = none → Try (W.setErr e "name" name s) (fun e' s => K true e' s) fun _ s => Try (W.setErr e "obj" v s) (fun e' s => K true e' s) fun _ s => K false e s)
def NamedAt (W : World O E S) (v name : O) (e : E) (s : S) (y : Res E S β) : Prop := ContextAt W v name e s fun _ e s => y = (.error (.out e), s)
/-- What a slot gives, and an AttributeError of it with the name and the object -/
def SlotAt (W : World O E S) (v name : O) (r : Except E O × S) (y : Res E S O) : Prop := Try r (fun e s => NamedAt W v name e s y) fun r s => y = (.ok r, s)
def MissingAt (W : World O E S) (tp v name : O) (tail : String) (s : S) (y : Res E S β) : Prop :=
  Made (W.newExc "AttributeError" (codes ("'" ++ cut 100 (W.tpName tp s) ++ "' object has no attribute '") ++ W.chars name s ++ codes tail) s) fun e s => NamedAt W v name e s y
/-- The name is no str. -/
def NoStrAt (W : World O E S) (name : O) (s : S) (y : Res E S β) : Prop := Raised W "TypeError" (codes ("attribute name must be string, not '" ++ cut 200 (W.tpName (W.typeOf name s) s) ++ "'")) s y
/-- PyObject_GetOptionalAttrString() -/
def OptAt (W : World O E S) (v : O) (name : List Nat) (s : S) (y : Res E S β) (K : Option O → S → Prop) : Prop := Opt (W.getattr (W.typeOf v s) s) (Ask (W.fromString name s) y fun n s => Ask (W.optAttr v n s) y K)
  fun f => Try (f v name s) (fun e s => (W.attrErr e s = true → K none s) ∧ (W.attrErr e s = false → y = (.error (.out e), s))) fun r s => K (some r) s
/-- NULL as the value with an exception e that is set: a SystemError, whose `__context__` is e -/
def MisuseAt (W : World O E S) (f : String) (e : E) (s : S) (y : Res E S Unit) : Prop :=
  Made (W.newExc "SystemError" (codes (f ++ "() must not be called with NULL value and an exception set")) (W.setExc none s)) fun e2 s => y = (.error (.out e2), W.setContext e2 e s)
/-- PyObject_SetAttr(v, name, value), where value is NULL for a deletion -/
def SetAt (W : World O E S) (v name : O) (value : Option O) (s : S) (y : Res E S Unit) : Prop :=
  (∀ e, value = none → W.exc s = some e → MisuseAt W "PyObject_SetAttr" e s y) ∧ (value ≠ none ∨ W.exc s = none →
    (W.isStr name s = false → NoStrAt W name s y) ∧ (W.isStr name s = true → ∀ tp, tp = W.typeOf v s → Made (W.intern name s) fun name s => Opt (W.setattro tp s)
      (Opt (W.setattr tp s) (∀ how, (value = none → how = "del") → (value ≠ none → how = "assign to") → ∀ what, (W.getattr tp s = none ∧ W.getattro tp s = none → what = "no attributes") → (¬(W.getattr tp s = none ∧ W.getattro tp s = none) → what = "only read-only attributes") →
          Raised W "TypeError" (codes ("'" ++ cut 100 (W.tpName tp s) ++ "' object has " ++ what ++ " (" ++ how ++ " .") ++ W.chars name s ++ codes ")") s y)
        fun f => Ask (W.utf8 name s) y fun t s => Ask (f v t value s) y fun _ s => y = (.ok (), s))
      fun f => Ask (f v name value s) y fun _ s => y = (.ok (), s)))
def SetStringAt (W : World O E S) (v : O) (name : List Nat) (value : Option O) (s : S) (y : Res E S Unit) : Prop :=
  (∀ e, value = none → W.exc s = some e → MisuseAt W "PyObject_SetAttrString" e s y) ∧ (value ≠ none ∨ W.exc s = none →
    Opt (W.setattr (W.typeOf v s) s) (Ask (W.internFrom name s) y fun n s => SetAt W v n value s y) fun f => Ask (f v name value s) y fun _ s => y = (.ok (), s))
/-- What the storing in a dict gives, whose KeyError is an AttributeError with the name and the object -/
def StoredAt (W : World O E S) (tp v name : O) (r : Except E Unit × S) (y : Res E S Unit) : Prop :=
  Try r (fun e s => (W.keyErr e s = true → MissingAt W tp v name "'" s y) ∧ (W.keyErr e s = false → y = (.error (.out e), s))) fun _ s => y = (.ok (), s)
/-- A pointer into v: tp_dictoffset from its start, or from its end, which is the end of its items rounded up to 8, for a negative one -/
def DictPtrIs (W : World O E S) (v : O) (s : S) (p : Option Int) : Prop := ∀ tp off, tp = W.typeOf v s → off = W.dictOffset tp s →
  (off = 0 → p = none) ∧ (0 < off → p = some ((W.addr v + off) % 2 ^ 64)) ∧
  (off < 0 → ∀ end_ used, used = W.basicSize tp s + ((W.size v s).natAbs : Int) * W.itemSize tp s → used ≤ end_ → end_ < used + 8 → end_ % 8 = 0 → p = some ((W.addr v + end_ + off) % 2 ^ 64))
/-- Where the value goes when no descriptor of the class takes it: the dict that is given, else the values or the dict of v, and without a place the AttributeError, which says that the attribute is read-only when the class has it -/
def StoreAt (W : World O E S) (tp v name : O) (value dict descr : Option O) (s : S) (y : Res E S Unit) : Prop :=
  Opt dict ((W.inlineValues tp s = true → StoredAt W tp v name (W.storeInline v name value s) y) ∧
      (W.inlineValues tp s = false → ∀ p, (W.managedDict tp s = true → p = some (W.managedPtr v s)) → (W.managedDict tp s = false → DictPtrIs W v s p) →
        Opt p (Opt descr ((W.genericSetattro tp s = true → MissingAt W tp v name "' and no __dict__ for setting new attributes" s y) ∧ (W.genericSetattro tp s = false → MissingAt W tp v name "'" s y))
            fun _ => Raised W "AttributeError" (codes ("'" ++ cut 100 (W.tpName tp s) ++ "' object attribute '") ++ W.chars name s ++ codes "' is read-only") s y)
          fun p => StoredAt W tp v name (W.dictPtrSet tp v p name value s) y))
    fun d => Opt value (StoredAt W tp v name (W.dictDel d name s) y) fun x => StoredAt W tp v name (W.dictSet d name x s) y
/-- What the class has under the name, whose tp_descr_set comes first -/
def LookAt (W : World O E S) (tp v name : O) (value dict : Option O) (s : S) (y : Res E S Unit) : Prop := Made (W.lookup tp name s) fun descr s =>
  Opt descr (StoreAt W tp v name value dict descr s y) fun d => Opt (W.descrSet (W.typeOf d s) s) (StoreAt W tp v name value dict descr s y) fun f => Ask (f d v value s) y fun _ s => y = (.ok (), s)
/-- _PyObject_GenericSetAttrWithDict(v, name, value, dict) -/
def GenericSetAt (W : World O E S) (v name : O) (value dict : Option O) (s : S) (y : Res E S Unit) : Prop :=
  (W.isStr name s = false → NoStrAt W name s y) ∧ (W.isStr name s = true → ∀ tp, tp = W.typeOf v s →
    (W.isReady tp s = true → LookAt W tp v name value dict s y) ∧ (W.isReady tp s = false → Ask (W.ready tp s) y fun _ s => LookAt W tp v name value dict s y))
end

structure Law (F : Fns) : Prop where
  getString : ∀ {O E S : Type} (W : World O E S) v name s y, Opt (W.getattr (W.typeOf v s) s) (Ask (W.fromString name s) y fun n s => Ask (W.getAttr v n s) y fun r s => y = (.ok r, s)) (fun f => Ask (f v name s) y fun r s => y = (.ok r, s)) ↔ Gives (F.getString W v name) s y
  hasStringE : ∀ {O E S : Type} (W : World O E S) v name s y, OptAt W v name s y (fun r s => (r = none → y = (.ok false, s)) ∧ (r ≠ none → y = (.ok true, s))) ↔ Gives (F.hasStringE W v name) s y
  /-- An exception is reported and is False. -/
  hasString : ∀ {O E S : Type} (W : World O E S) v name s y, (∀ Quiet : E → S → Prop, (∀ e s, Quiet e s ↔ y = (.ok false, W.unraisable (.out e) "Exception ignored in PyObject_HasAttrString(); consider using PyObject_HasAttrStringWithError(), PyObject_GetOptionalAttrString() or PyObject_GetAttrString()" s)) →
    Opt (W.getattr (W.typeOf v s) s) (Try (W.fromString name s) Quiet fun n s => Try (W.optAttr v n s) Quiet fun r s => (r = none → y = (.ok false, s)) ∧ (r ≠ none → y = (.ok true, s)))
      fun f => Try (f v name s) (fun e s => (W.attrErr e s = true → y = (.ok false, s)) ∧ (W.attrErr e s = false → Quiet e s)) fun _ s => y = (.ok true, s)) ↔ Gives (F.hasString W v name) s y
  setString : ∀ {O E S : Type} (W : World O E S) v name value s y, SetStringAt W v name value s y ↔ Gives (F.setString W v name value) s y
  delString : ∀ {O E S : Type} (W : World O E S) v name s y, SetStringAt W v name none s y ↔ Gives (F.delString W v name) s y
  getId : ∀ {O E S : Type} (W : World O E S) v name s y, Ask (W.fromId name s) y (fun n s => Ask (W.getAttr v n s) y fun r s => y = (.ok r, s)) ↔ Gives (F.getId W v name) s y
  context : ∀ {O E S : Type} (W : World O E S) v name e s y, ContextAt W v name e s (fun b e s => y = (.ok (b, e), s)) ↔ Gives (F.context W v name e) s y
  getStackRef : ∀ {O E S : Type} (W : World O E S) v name s y, ((W.isStr name s = false → NoStrAt W name s y) ∧ (W.isStr name s = true → ∀ tp, tp = W.typeOf v s → (W.typeGetattro tp s = true → SlotAt W v name (W.typeStackref v name s) y) ∧
    (W.typeGetattro tp s = false → Opt (W.getattro tp s) (Opt (W.getattr tp s) (MissingAt W tp v name "'" s y) fun f => Ask (W.utf8 name s) y fun t s => SlotAt W v name (f v t s) y) fun f => SlotAt W v name (f v name s) y))) ↔ Gives (F.getStackRef W v name) s y
  optString : ∀ {O E S : Type} (W : World O E S) v name s y, OptAt W v name s y (fun r s => y = (.ok r, s)) ↔ Gives (F.optString W v name) s y
  hasE : ∀ {O E S : Type} (W : World O E S) v name s y, Ask (W.optAttr v name s) y (fun r s => (r = none → y = (.ok false, s)) ∧ (r ≠ none → y = (.ok true, s))) ↔ Gives (F.hasE W v name) s y
  has : ∀ {O E S : Type} (W : World O E S) v name s y, Try (W.optAttr v name s) (fun e s => y = (.ok false, W.unraisable (.out e) "Exception ignored in PyObject_HasAttr(); consider using PyObject_HasAttrWithError(), PyObject_GetOptionalAttr() or PyObject_GetAttr()" s))
    (fun r s => (r = none → y = (.ok false, s)) ∧ (r ≠ none → y = (.ok true, s))) ↔ Gives (F.has W v name) s y
  set : ∀ {O E S : Type} (W : World O E S) v name value s y, SetAt W v name value s y ↔ Gives (F.set W v name value) s y
  del : ∀ {O E S : Type} (W : World O E S) v name s y, SetAt W v name none s y ↔ Gives (F.del W v name) s y
  dictPtr : ∀ {O E S : Type} (W : World O E S) v s p, DictPtrIs W v s p ↔ p = F.dictPtr W v s
  genericGet : ∀ {O E S : Type} (W : World O E S) v name s y, Ask (W.genericGet v name none 0 s) y (fun r s => y = (.ok r, s)) ↔ Gives (F.genericGet W v name) s y
  genericSetDict : ∀ {O E S : Type} (W : World O E S) v name value dict s y, GenericSetAt W v name value dict s y ↔ Gives (F.genericSetDict W v name value dict) s y
  genericSet : ∀ {O E S : Type} (W : World O E S) v name value s y, GenericSetAt W v name value none s y ↔ Gives (F.genericSet W v name value) s y
  /-- The third argument is not looked at. -/
  setDict : ∀ {O E S : Type} (W : World O E S) v value c s y, Opt value (Raised W "TypeError" (codes "cannot delete __dict__") s y) (fun x => Ask (W.setDict v x s) y fun _ s => y = (.ok (), s)) ↔ Gives (F.setDict W v value c) s y
  weakPtr : ∀ {O E S : Type} (W : World O E S) v s p, ((W.isType v s = true ∧ W.staticBuiltin v s = true → p = W.staticWeak v s) ∧ (¬(W.isType v s = true ∧ W.staticBuiltin v s = true) → p = (W.addr v + W.weakOffset (W.typeOf v s) s) % 2 ^ 64)) ↔ p = F.weakPtr W v s
end PyLean.CoreLibs.Oat
