import PyLean.TextLibs.Ws.Body

/-! What the methods of `WeakSet` do, on every path. Each statement holds of exactly one outcome. -/

namespace PyLean.TextLibs.Ws

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

section
variable {U O α : Type} (W : World U O)

/-- `self.data` is read, then the call is made on it, with the arguments that come from the steps `args`. -/
def OnData (R : Res U α) (x : O) (method : String) (args : U → (List O → U → Prop) → Prop) (s : U) (k : O → U → Prop) : Prop :=
  Then (W.attr "data" x s) R fun d s => args s fun l s => Then (W.call method (d :: l) s) R k
def nothing (s : U) (k : List O → U → Prop) : Prop := k [] s
def one (m : M U O) (R : Res U α) (s : U) (k : List O → U → Prop) : Prop := Then (m s) R fun v s => k [v] s
def InitSteps (a : O × Opt O) (s : U) (R : Res U Unit) : Prop :=
  let d := a.2.getD W.none
  Then (W.call "set()" [] s) R fun e s => Then (W.setattr "data" a.1 e s) R fun _ s => Then (W.call "ref(_)" [a.1] s) R fun r s => Then (W.call "_remove(selfref=_)" [r] s) R fun f s =>
    Then (W.setattr "_remove" a.1 f s) R fun _ s => if W.isNone d = true then Ret R () s else Then (W.call "_.update(_)" [a.1, d] s) R fun _ s => Ret R () s
theorem init_only : Only (InitSteps W) fun a => init W a.1 a.2 := by
  intro a s R; rw [then_run]; unfold InitSteps init void; dsimp only
  steps [Ret]
  walk
/-- Nothing if the WeakSet is dead, else the reference is discarded from its data. -/
def RemoverSteps (a : O × O) (s : U) (R : Res U Unit) : Prop :=
  Then (W.call "_()" [a.2] s) R fun x s => if W.isNone x = true then Ret R () s else OnData W R x "_.discard(_)" (fun s k => k [a.1] s) s fun _ s => Ret R () s
theorem remover_only : Only (RemoverSteps W) fun a => remover W a.1 a.2 := by
  intro a s R; rw [then_run]; unfold RemoverSteps remover void dat OnData; steps [Ret]; walk
/-- The references of a copy of the data are asked one by one, each when the one before has been given on; what is not None is given on. -/
def IterSteps (n : Nat) (yld : O → M U Unit) (x : O) (s : U) (R : Res U Unit) : Prop :=
  OnData W R x "_.copy()" nothing s fun c s => Each W n R c (fun _ r s k => Then (W.call "_()" [r] s) R fun i s => if W.isNone i = true then k () s else Then (yld i s) R k) () s (Ret R)
theorem iter_only (n : Nat) (yld : O → M U Unit) : Only (IterSteps W n yld) (iter W n yld) := by
  intro x s R; rw [then_run]; unfold IterSteps iter dat OnData nothing; steps [Ret]
  refine then_congr fun d s => then_congr fun c s => each_iff W n R c (fun _ r s k => ?_) () s _
  steps []
  walk
def LenSteps (x : O) (s : U) (R : Res U Int) : Prop := Then (W.attr "data" x s) R fun d s => R = W.num "len(_)" [d] s
theorem len_only : Only (LenSteps W) (len W) := by intro a s R; rw [then_run]; unfold LenSteps len dat; steps []; exact then_congr fun _ _ => then_run
/-- False for an object that has no weak references; another exception goes out. -/
def ContainsSteps (a : O × O) (s : U) (R : Res U Bool) : Prop :=
  Tries (W.call "ref(_)" [a.2] s) (fun r s => Then (W.attr "data" a.1 s) R fun d s => R = W.test "_ in _" [r, d] s) fun e s => if W.isExc "TypeError" e = true then Ret R false s else Err R e s
theorem contains_only : Only (ContainsSteps W) fun a => contains W a.1 a.2 := by
  intro a s R; rw [then_run]; unfold ContainsSteps contains dat; rw [then_bind, then_try, tries_bind]
  refine tries_congr (fun r s => ?_) fun e s => ?_
  · rw [tries_pure]; steps []; exact then_congr fun _ _ => then_run
  · split <;> simp only [then_pure, Err, Ret]
def ReduceSteps (x : O) (s : U) (R : Res U O) : Prop :=
  Then (W.attr "__class__" x s) R fun c s => Then (W.call "list(_)" [x] s) R fun l s => Then (W.call "_.__getstate__()" [x] s) R fun t s => Ret R (W.tup [c, W.tup [l], t]) s
theorem reduce_only : Only (ReduceSteps W) (reduce W) := by intro a s R; rw [then_run]; unfold ReduceSteps reduce; steps [Ret]
def AddSteps (a : O × O) (s : U) (R : Res U Unit) : Prop :=
  OnData W R a.1 "_.add(_)" (fun s k => Then (W.attr "_remove" a.1 s) R fun f s => Then (W.call "ref(_, _)" [a.2, f] s) R fun r s => k [r] s) s fun _ s => Ret R () s
theorem add_only : Only (AddSteps W) fun a => add W a.1 a.2 := by intro a s R; rw [then_run]; unfold AddSteps add dat void OnData; steps [Ret]
def ClearSteps (x : O) (s : U) (R : Res U Unit) : Prop := OnData W R x "_.clear()" nothing s fun _ s => Ret R () s
theorem clear_only : Only (ClearSteps W) (clear W) := by intro a s R; rw [then_run]; unfold ClearSteps clear dat void OnData nothing; steps [Ret]
def CopySteps (x : O) (s : U) (R : Res U O) : Prop := R = W.call "_.__class__(_)" [x, x] s
theorem copy_only : Only (CopySteps W) (copy W) := fun _ _ _ => Iff.rfl
/-- References are popped until one gives an object, which is the outcome. A KeyError of the pop is KeyError 'pop from empty WeakSet'. -/
def PopSteps (n : Nat) (x : O) (s : U) (R : Res U O) : Prop :=
  let bad (e : PyExc) (s : U) : Prop := Err R (if W.isExc "KeyError" e = true then .named "KeyError" "'pop from empty WeakSet'" else e) s
  WhileThen R (fun (_ : Unit) s k => Tries (W.attr "data" x s) (fun d s => Tries (W.call "_.pop()" [d] s) (fun r s => Then (W.call "_()" [r] s) R fun i s => if W.isNone i = true then k (.inl ()) s else k (.inr i) s) bad) bad)
    (Ret R) n () s
theorem pop_only (n : Nat) : Only (PopSteps W n) (pop W n) := by
  intro x s R; rw [then_run]; unfold PopSteps pop dat; dsimp only
  refine (while_iff R (fun _ s k => ?_) _ n () s).symm
  rw [then_bind, then_try, tries_bind]
  refine tries_congr (fun d s => tries_congr (fun r s => ?_) fun e s => ?_) fun e s => ?_
  · steps []; walk
  all_goals split <;> simp only [then_raise, Err]
def DropSteps (method : String) (a : O × O) (s : U) (R : Res U Unit) : Prop := OnData W R a.1 method (one (W.call "ref(_)" [a.2]) R) s fun _ s => Ret R () s
theorem drop_only (method : String) : Only (DropSteps W method) fun a => drop W method a.1 a.2 := by intro a s R; rw [then_run]; unfold DropSteps drop dat void OnData one; steps [Ret]
def UpdateSteps (n : Nat) (a : O × O) (s : U) (R : Res U Unit) : Prop := Each W n R a.2 (fun _ e s k => Then (W.call "_.add(_)" [a.1, e] s) R fun _ s => k () s) () s (Ret R)
theorem update_only (n : Nat) : Only (UpdateSteps W n) fun a => update W n a.1 a.2 := by
  intro a s R; rw [then_run]; unfold UpdateSteps update; steps [Ret]
  exact each_iff W n R a.2 (fun _ r s k => by unfold void; steps []) () s _
def IorSteps (a : O × O) (s : U) (R : Res U O) : Prop := Then (W.call "_.update(_)" [a.1, a.2] s) R fun _ s => Ret R a.1 s
theorem ior_only : Only (IorSteps W) fun a => ior W a.1 a.2 := by intro a s R; rw [then_run]; unfold IorSteps ior; steps [Ret]
def ViaCopySteps (method : String) (a : O × O) (s : U) (R : Res U O) : Prop := Then (W.call "_.copy()" [a.1] s) R fun c s => Then (W.call method [c, a.2] s) R fun _ s => Ret R c s
theorem viaCopy_only (method : String) : Only (ViaCopySteps W method) fun a => viaCopy W method a.1 a.2 := by intro a s R; rw [then_run]; unfold ViaCopySteps viaCopy; steps [Ret]
def ViaOpSteps (method : String) (a : O × O) (s : U) (R : Res U Unit) : Prop := Then (W.call method [a.1, a.2] s) R fun _ s => Ret R () s
theorem viaOp_only (method : String) : Only (ViaOpSteps W method) fun a => viaOp W method a.1 a.2 := by intro a s R; rw [then_run]; unfold ViaOpSteps viaOp void; steps [Ret]
/-- The generator expression over the iterator of `o`, which is asked for before the call -/
def GenOf (gen : String) (more : List O) (o : O) (R : Res U α) (s : U) (k : List O → U → Prop) : Prop := Then (W.call "iter(_)" [o] s) R fun it s => Then (W.call gen (it :: more) s) R fun g s => k [g] s
theorem withRefs_iff (R : Res U α) (method gen : String) (more : List O) (x o : O) (s : U) (k : O → U → Prop) :
    OnData W R x method (GenOf W gen more o R) s k ↔ Then (withRefs W method gen more x o s) R k := by unfold OnData GenOf withRefs dat; steps []
/-- The data are cleared if both are the same object; self is given. -/
def OrClearSteps (method gen : String) (self : Bool) (a : O × O) (s : U) (R : Res U O) : Prop :=
  (a.1 = a.2 → OnData W R a.1 "_.clear()" nothing s fun _ s => Ret R a.1 s) ∧ (a.1 ≠ a.2 → OnData W R a.1 method (GenOf W gen (if self = true then [a.1] else []) a.2 R) s fun _ s => Ret R a.1 s)
theorem orClear_only (method gen : String) (self : Bool) : Only (OrClearSteps W method gen self) fun a => orClear W method gen self a.1 a.2 := by
  intro ⟨x, o⟩ s R; unfold OrClearSteps orClear; dsimp only
  rw [then_run]
  by_cases h : x = o
  · simp only [h, ne_eq, not_true, true_implies, false_implies, and_true]
    rw [← h, if_pos ((W.same_eq x x).2 rfl)]
    unfold OnData nothing dat; steps [Ret]
  · have hs : ¬W.same x o = true := fun e => h ((W.same_eq x o).1 e)
    simp only [h, ne_eq, not_false_eq_true, true_implies, false_implies, true_and]
    rw [if_neg hs, withRefs_iff]
    steps [Ret]
def InterSteps (a : O × O) (s : U) (R : Res U O) : Prop := GenOf W "(item for item in _ if item in self), self" [a.1] a.2 R s fun l s => R = W.call "_.__class__(_)" (a.1 :: l) s
theorem inter_only : Only (InterSteps W) fun a => inter W a.1 a.2 := by
  intro a s R; rw [then_run]; unfold InterSteps inter GenOf; steps []; exact then_congr fun _ _ => then_congr fun _ _ => then_run
def IandSteps (a : O × O) (s : U) (R : Res U O) : Prop := OnData W R a.1 "_.intersection_update(_)" (GenOf W genRefs [] a.2 R) s fun _ s => Ret R a.1 s
theorem iand_only : Only (IandSteps W) fun a => iand W a.1 a.2 := by intro a s R; rw [then_run]; unfold IandSteps iand; rw [withRefs_iff]; steps [Ret]
def SubsetSteps (method : String) (a : O × O) (s : U) (R : Res U O) : Prop := OnData W R a.1 method (GenOf W genRefs [] a.2 R) s fun v s => Ret R v s
theorem subset_only (method : String) : Only (SubsetSteps W method) fun a => withRefs W method genRefs [] a.1 a.2 := by intro a s R; rw [then_run]; unfold SubsetSteps; rw [withRefs_iff]; rfl
/-- `set(map(ref, o))`, made after `self.data` is read -/
def SetOf (o : O) (R : Res U α) (s : U) (k : List O → U → Prop) : Prop := Then (W.call "map(ref, _)" [o] s) R fun m s => Then (W.call "set(_)" [m] s) R fun t s => k [t] s
def OrderSteps (op : String) (a : O × O) (s : U) (R : Res U O) : Prop := OnData W R a.1 op (SetOf W a.2 R) s fun v s => Ret R v s
theorem order_only (op : String) : Only (OrderSteps W op) fun a => order W op a.1 a.2 := by intro a s R; rw [then_run]; unfold OrderSteps order OnData SetOf dat; steps [Ret]
def EqSteps (a : O × O) (s : U) (R : Res U O) : Prop := Then (W.test "isinstance(_, _.__class__)" [a.2, a.1] s) R fun t s => if t = true then OrderSteps W "_ == _" a s R else Ret R W.notImplemented s
theorem eq_only : Only (EqSteps W) fun a => eq W a.1 a.2 := by
  intro a s R; rw [then_run]; unfold EqSteps eq; steps [Ret]
  refine then_congr fun t s => ?_
  cases t <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
  rw [order_only W "_ == _" a s R]; exact then_run
def UnionSteps (a : O × O) (s : U) (R : Res U O) : Prop := Then (W.call "(e for s in (self, other) for e in s), self, other" [a.1, a.2] s) R fun g s => R = W.call "_.__class__(_)" [a.1, g] s
theorem union_only : Only (UnionSteps W) fun a => union W a.1 a.2 := by intro a s R; rw [then_run]; unfold UnionSteps union; steps []; exact then_congr fun _ _ => then_run
def DisjointSteps (a : O × O) (s : U) (R : Res U Bool) : Prop := Then (W.call "_.intersection(_)" [a.1, a.2] s) R fun i s => Then (W.num "len(_)" [i] s) R fun k s => Ret R (decide (k = 0)) s
theorem disjoint_only : Only (DisjointSteps W) fun a => isdisjoint W a.1 a.2 := by intro a s R; rw [then_run]; unfold DisjointSteps isdisjoint; steps [Ret]
def ReprSteps (x : O) (s : U) (R : Res U O) : Prop := Then (W.attr "data" x s) R fun d s => R = W.call "repr(_)" [d] s
theorem repr_only : Only (ReprSteps W) (repr W) := by intro a s R; rw [then_run]; unfold ReprSteps repr dat; steps []; exact then_congr fun _ _ => then_run

/-! ### The generator expressions -/

def RefsSteps (n : Nat) (yld : O → M U Unit) (it : O) (s : U) (R : Res U Unit) : Prop := ForThen W R (fun (_ : Unit) i s k => Then (W.call "ref(_)" [i] s) R fun r s => Then (yld r s) R k) it (Ret R) n () s
theorem refs_only (n : Nat) (yld : O → M U Unit) : Only (RefsSteps W n yld) (refsGen W n yld) := by
  intro it s R; rw [then_run]; exact (for_iff W R (fun _ i s k => by steps []) it _ n () s).symm
def RefsRemSteps (n : Nat) (yld : O → M U Unit) (a : O × O) (s : U) (R : Res U Unit) : Prop :=
  ForThen W R (fun (_ : Unit) i s k => Then (W.attr "_remove" a.1 s) R fun f s => Then (W.call "ref(_, _)" [i, f] s) R fun r s => Then (yld r s) R k) a.2 (Ret R) n () s
theorem refsRem_only (n : Nat) (yld : O → M U Unit) : Only (RefsRemSteps W n yld) fun a => refsRemGen W n yld a.1 a.2 := by
  intro a s R; rw [then_run]; exact (for_iff W R (fun _ i s k => by steps []) a.2 _ n () s).symm
def InSteps (n : Nat) (yld : O → M U Unit) (a : O × O) (s : U) (R : Res U Unit) : Prop :=
  ForThen W R (fun (_ : Unit) i s k => Then (W.test "_ in _" [i, a.1] s) R fun t s => if t = true then Then (yld i s) R k else k () s) a.2 (Ret R) n () s
theorem in_only (n : Nat) (yld : O → M U Unit) : Only (InSteps W n yld) fun a => inGen W n yld a.1 a.2 := by
  intro a s R; rw [then_run]; exact (for_iff W R (fun _ i s k => by steps []; walk) a.2 _ n () s).symm
/-- All that `x` gives, and then all that `o` gives; `o` is asked for its iterator after `x` has ended. -/
def UnionGenSteps (n : Nat) (yld : O → M U Unit) (a : O × O) (s : U) (R : Res U Unit) : Prop :=
  Each W n R a.1 (fun _ e s k => Then (yld e s) R k) () s fun _ s => Each W n R a.2 (fun _ e s k => Then (yld e s) R k) () s (Ret R)
theorem unionGen_only (n : Nat) (yld : O → M U Unit) : Only (UnionGenSteps W n yld) fun a => unionGen W n yld a.1 a.2 := by
  intro a s R; rw [then_run]; unfold UnionGenSteps unionGen
  have h := fun (o : O) (s : U) (k : Unit → U → Prop) => each_iff W n R o (step := fun (_ : Unit) e s k => Then (yld e s) R k) (body := fun _ e => yld e) (fun _ e s k => Iff.rfl) () s k
  simp only [h]
  simp only [eachX]
  steps [Ret]
  rfl

/-! ### What the guards give -/

/-- What `m` gives has the property. -/
def Gives (P : O → Prop) (m : M U O) : Prop := ∀ s v s', m s = (.ok v, s') → P v
/-- `pop` never gives a dead item, which would be None, and `__iter__` never gives one on: what a consumer would do with None makes no difference. -/
def Alive : Prop := (∀ n x, Gives (fun v => W.isNone v = false) (pop W n x)) ∧
  ∀ n x (yld yld' : O → M U Unit), (∀ v, W.isNone v = false → yld v = yld' v) → iter W n yld x = iter W n yld' x
theorem alive_proven : Alive W := by
  refine ⟨fun n x s v s' h => ?_, fun n x yld yld' h => ?_⟩
  · have hw : ∀ (R : Res U O) n s, WhileThen R (fun (_ : Unit) s k => Tries (W.attr "data" x s) (fun d s => Tries (W.call "_.pop()" [d] s) (fun r s => Then (W.call "_()" [r] s) R fun i s =>
        if W.isNone i = true then k (.inl ()) s else k (.inr i) s) fun e s => Err R (if W.isExc "KeyError" e = true then .named "KeyError" "'pop from empty WeakSet'" else e) s)
        fun e s => Err R (if W.isExc "KeyError" e = true then .named "KeyError" "'pop from empty WeakSet'" else e) s) (Ret R) n () s → R = (.ok v, s') → W.isNone v = false := by
      intro R n
      induction n with
      | zero => intro s h e; unfold WhileThen Err at h; rw [h] at e; simp at e
      | succ n ih =>
        intro s h e
        unfold WhileThen at h
        rcases h1 : W.attr "data" x s with ⟨e1 | d, s1⟩
        · have := h.2 e1 s1 h1; unfold Err at this; rw [this] at e; simp at e
        have h := h.1 d s1 h1
        rcases h2 : W.call "_.pop()" [d] s1 with ⟨e1 | r, s2⟩
        · have := h.2 e1 s2 h2; unfold Err at this; rw [this] at e; simp at e
        have h := h.1 r s2 h2
        dsimp only at h
        rcases h3 : W.call "_()" [r] s2 with ⟨e1 | i, s3⟩
        · rw [h3, then_error] at h; rw [h] at e; simp at e
        rw [h3, then_ok] at h
        by_cases hi : W.isNone i = true
        · rw [if_pos hi] at h; exact ih s3 h e
        · rw [if_neg hi] at h
          unfold Ret at h; rw [h] at e
          simp only [Prod.mk.injEq, Except.ok.injEq] at e
          rw [← e.1]; simpa using hi
    exact hw (pop W n x s) n s ((pop_only W n x s _).2 rfl) h
  · unfold iter
    congr 1; funext d; congr 1; funext c; congr 1; funext it
    congr 1; funext _ r
    congr 1; funext i
    by_cases hi : W.isNone i = true
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi, h i (by simpa using hi)]
end
end PyLean.TextLibs.Ws
