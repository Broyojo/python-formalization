import PyLean.TextLibs.Mp.Task
import PyLean.TextLibs.Tn.Space
import PyLean.TextLibs.Pm.Plat
import PyLean.Binary64.Dtoa

/-! Lib/multiprocessing/pool.py: loops, lists that others change, and the other steps that the methods of Pool share -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw (newList NewList newList_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (sysA SysA sysA_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (neV NeV neV_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Tn (toIndex ToIndex toIndex_iff)

/-- The exception that is being handled, in the log of a call that is made meanwhile -/
def within (e : X) : List (T × V) := [(cs "sys.exception()", excV e)]
def tup (l : List V) : V := Dt.tupleV l
/-! ### `try: a = m; except c as e: h(e); else: k(a)` -/
def tryK {α β : Type} (m : M α) (c : List String) (h : X → M β) (k : α → M β) : M β := fun w s => Else (m w s) c (fun e s => h e w s) fun a s => k a w s
theorem tryK_run {α β : Type} {m : M α} {c} {h : X → M β} {k : α → M β} {w s} : tryK m c h k w s = Else (m w s) c (fun e s => h e w s) fun a s => k a w s := rfl
theorem tryK_le {α β : Type} {m : M α} {c} {h h' : X → M β} {k k' : α → M β} (h1 : ∀ e, Le (h e) (h' e)) (h2 : ∀ a, Le (k a) (k' a)) : Le (tryK m c h k) (tryK m c h' k') := by
  intro w s q
  unfold tryK Else at q ⊢
  rcases e : m w s with ⟨x | a, t⟩
  · rw [e] at q; dsimp only at q ⊢
    by_cases i : c.any x.is = true
    · rw [if_pos i] at q ⊢; rw [if_pos i]; exact h1 _ _ _ q
    · rw [if_neg i, if_neg i]
  · rw [e] at q; exact h2 _ _ _ q

/-- The same when the tried part has a limit of turns too; the end of the turns is no exception that is caught. -/
theorem tryK_le' {α β : Type} {m m' : M α} {c} {h h' : X → M β} {k k' : α → M β} (h0 : Le m m') (h1 : ∀ e, Le (h e) (h' e)) (h2 : ∀ a, Le (k a) (k' a)) (hc : ¬c.any fuelX.is = true := by decide) : Le (tryK m c h k) (tryK m' c h' k') := by
  intro w s q
  have e : m' w s = m w s := h0 w s fun z => q (by
    unfold tryK Else
    rcases f : m w s with ⟨x | a, t⟩
    · rw [f] at z; cases z; dsimp only; rw [if_neg hc]
    · rw [f] at z; cases z)
  have r := tryK_le (m := m) (c := c) h1 h2 w s q
  unfold tryK at r ⊢; rw [e]; exact r
theorem os_some {α : Type} {a : α} {P : α → Prop} {Q : Prop} : OnSome (some a) P Q ↔ P a := ⟨fun q => q.1 a rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
theorem os_none {α : Type} {P : α → Prop} {Q : Prop} : OnSome none P Q ↔ Q := ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-! ### `while` -/
/-- step gives the next state, or the result; n turns at most -/
def loopW {A B : Type} (step : A → M (A ⊕ B)) : Nat → A → M B
  | 0, _ => raise fuelX
  | n + 1, a => fun w s => Then (step a w s) fun r s => match r with | .inl a => loopW step n a w s | .inr b => (.ok b, s)
def LoopW {A B : Type} (Step : A → S → R (A ⊕ B) → Prop) (y : R B) : Nat → A → S → Prop
  | 0, _, s => y = (.error fuelX, s)
  | n + 1, a, s => Got (Step a s) y fun r s => (∀ a, r = .inl a → LoopW Step y n a s) ∧ (∀ b, r = .inr b → y = (.ok b, s))
theorem loopW_iff {A B : Type} {Step : A → S → R (A ⊕ B) → Prop} {step w} {y : R B} (h : ∀ a s z, Step a s z ↔ z = step a w s) : ∀ n a s, LoopW Step y n a s ↔ y = loopW step n a w s
  | 0, _, _ => Iff.rfl
  | n + 1, a, s => by
    unfold LoopW loopW
    refine got_iff (h a s) fun r s => ?_
    cases r with
    | inl a => exact ⟨fun q => (loopW_iff h n a s).1 (q.1 a rfl), fun q => ⟨fun _ e => (by cases e; exact (loopW_iff h n a s).2 q), fun _ e => by cases e⟩⟩
    | inr b => exact ⟨fun q => q.2 b rfl, fun q => ⟨fun _ e => (by cases e), fun _ e => by cases e; exact q⟩⟩
theorem loopW_le {A B : Type} {step step' : A → M (A ⊕ B)} (h : ∀ a, Le (step a) (step' a)) : ∀ n a, Le (loopW step n a) (loopW step' (n + 1) a)
  | 0, _ => le_none _
  | n + 1, a => fun w s q => by
    unfold loopW at q ⊢
    rcases e : step a w s with ⟨x | r, t⟩
    · have : step' a w s = step a w s := h a w s (by rw [e]; intro z; rw [e] at q; exact q (by cases z; rfl))
      rw [this, e]; rfl
    · have : step' a w s = step a w s := h a w s (by rw [e]; intro z; cases z)
      rw [this, e]; rw [e] at q
      cases r with
      | inl a => exact loopW_le h n a w t q
      | inr b => rfl

/-! ### A list that others change: it has a number, and the state what it holds (Sx/Xml.lean) -/
def atL (v : V) (s : S) : Option (List V) := match refOf v with | some i => (s.attrs (place i)).bind listOf | none => listOf v
/-- What the list v has now -/
def readL (v : V) : M (List V) := fun _ s => match atL v s with | some l => (.ok l, s) | none => (.error badShape, s)
def ReadL {β : Type} (v : V) (s : S) (y : R β) (K : List V → Prop) : Prop := OnSome (atL v s) K (y = (.error badShape, s))
theorem readL_iff {β : Type} {v w s} {y : R β} {K : List V → Prop} {k : List V → S → R β} (h : ∀ l, K l ↔ y = k l s) : ReadL v s y K ↔ y = Then (readL v w s) k := by
  unfold ReadL readL; cases atL v s with
  | some l => exact os_some.trans (h l)
  | none => exact os_none
/-- One turn of forL, for the place p.1 -/
def turnL {A : Type} (v : V) (body : V → A → M A) (p : Nat × A) : M ((Nat × A) ⊕ A) := do
  let l ← readL v
  onSome l[p.1]? (fun x => do let a ← body x p.2; return Sum.inl (p.1 + 1, a)) (return Sum.inr p.2)
def TurnL {A : Type} (v : V) (Body : V → A → S → R A → Prop) (p : Nat × A) (s : S) (z : R ((Nat × A) ⊕ A)) : Prop :=
  ReadL v s z fun l => OnSome l[p.1]? (fun x => Got (Body x p.2 s) z fun a s => z = (.ok (Sum.inl (p.1 + 1, a)), s)) (z = (.ok (Sum.inr p.2), s))
theorem turnL_iff {A : Type} {v} {Body : V → A → S → R A → Prop} {body : V → A → M A} {p w s z} (h : ∀ x a s z, Body x a s z ↔ z = body x a w s) : TurnL v Body p s z ↔ z = turnL v body p w s := by
  unfold TurnL turnL; rw [bind_run]
  exact readL_iff fun _ => onSome_iff (fun x => by rw [bind_run]; exact got_iff (h x _ _) fun _ _ => Iff.rfl) Iff.rfl
/-- `for x in v: a = body(x, a)` over such a list, which is looked at anew for each place -/
def forL {A : Type} (v : V) (body : V → A → M A) (n : Nat) (a : A) : M A := loopW (turnL v body) n (0, a)
def ForL {A : Type} (v : V) (Body : V → A → S → R A → Prop) (n : Nat) (a : A) (_ : World) (s : S) (y : R A) : Prop := LoopW (TurnL v Body) y n (0, a) s
theorem forL_iff {A : Type} {v} {Body : V → A → S → R A → Prop} {body : V → A → M A} {n a w s y} (h : ∀ x a s z, Body x a s z ↔ z = body x a w s) : ForL v Body n a w s y ↔ y = forL v body n a w s :=
  loopW_iff (fun p s z => turnL_iff (p := p) (s := s) (z := z) h) _ _ _
theorem forL_le {A : Type} {v} {body body' : V → A → M A} (h : ∀ x a, Le (body x a) (body' x a)) {n a} : Le (forL v body n a) (forL v body' (n + 1) a) :=
  loopW_le (fun _ => le_bind (le_refl _) fun _ => le_onSome (fun _ => le_bind (h _ _) fun _ => le_refl _) (le_refl _)) _ _
/-- `len(v)`, of such a list too -/
def sizeOf' (v : V) : M V := fun w s => match atL v s with | some l => (.ok (.int l.length), s) | none => lenM v w s
def SizeOf' (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (atL v s) (fun l => y = (.ok (.int l.length), s)) (LenAt v w s y)
theorem sizeOf'_iff {v w s y} : SizeOf' v w s y ↔ y = sizeOf' v w s := by
  unfold SizeOf' sizeOf'; cases atL v s with
  | some l => exact os_some
  | none => exact os_none.trans len_iff
/-- `v.append(x)` and `del v[i]` for such a list -/
def pushL (v x : V) : M V := do let l ← readL v; writeTo v (V.list (l ++ [x]))
def PushL (v x : V) (_ : World) (s : S) (y : R V) : Prop := ReadL v s y fun l => WriteTo v (V.list (l ++ [x])) s y
theorem pushL_iff {v x w s y} : PushL v x w s y ↔ y = pushL v x w s := by unfold pushL; rw [bind_run]; exact readL_iff fun _ => writeTo_iff
def outX (what : String) : X := builtinX "IndexError" ["LookupError"] (cs ("list " ++ what ++ "index out of range"))
def atI (v : V) (i : Nat) : M V := do let l ← readL v; onSome l[i]? (fun x => return x) (raise (outX ""))
def AtI (v : V) (i : Nat) (_ : World) (s : S) (y : R V) : Prop := ReadL v s y fun l => OnSome l[i]? (fun x => y = (.ok x, s)) (y = (.error (outX ""), s))
theorem atI_iff {v i w s y} : AtI v i w s y ↔ y = atI v i w s := by unfold atI; rw [bind_run]; exact readL_iff fun _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl
def dropI (v : V) (i : Nat) : M V := do let l ← readL v; if i < l.length then writeTo v (V.list (l.take i ++ l.drop (i + 1))) else raise (outX "assignment ")
def DropI (v : V) (i : Nat) (_ : World) (s : S) (y : R V) : Prop := ReadL v s y fun l => (i < l.length → WriteTo v (V.list (l.take i ++ l.drop (i + 1))) s y) ∧ (¬i < l.length → y = (.error (outX "assignment "), s))
theorem dropI_iff {v i w s y} : DropI v i w s y ↔ y = dropI v i w s := by unfold dropI; rw [bind_run]; exact readL_iff fun _ => by rw [ite_run]; exact if_iff writeTo_iff Iff.rfl
/-- Has the list a member now? An object is asked for its truth. -/
def anyL (v : V) : M V := fun w s => match atL v s with | some l => (.ok (.bool (decide (l ≠ []))), s) | none => ifV v (return .bool true) (return .bool false) w s
def AnyL (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (atL v s) (fun l => (l ≠ [] → y = (.ok (.bool true), s)) ∧ (¬l ≠ [] → y = (.ok (.bool false), s))) (IfV v w s y (fun s => y = (.ok (.bool true), s)) fun s => y = (.ok (.bool false), s))
theorem anyL_iff {v w s y} : AnyL v w s y ↔ y = anyL v w s := by
  unfold AnyL anyL; cases atL v s with
  | some l => exact os_some.trans yes_no
  | none => exact os_none.trans (ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl)

/-! ### Attributes and calls -/
/-- The attributes of self with these names, read one after the other -/
def owns (c : String) : List String → M (List V) | [] => return [] | n :: l => do let v ← ownA n c; let r ← owns c l; return v :: r
def Owns (c : String) : List String → S → R (List V) → Prop | [], s, y => y = (.ok [], s) | n :: l, s, y => Own s n c y fun v => Got (Owns c l s) y fun r s => y = (.ok (v :: r), s)
theorem owns_iff {c w} : ∀ {l s y}, Owns c l s y ↔ y = owns c l w s
  | [], _, _ => Iff.rfl
  | n :: l, s, y => by unfold Owns owns; simp only [bind_run]; exact own_iff fun _ => got_iff (fun _ => owns_iff) fun _ _ => Iff.rfl
/-- The same as an argument of Got -/
def OwnsAt (c : String) (l : List String) (_ : World) (s : S) (y : R (List V)) : Prop := Owns c l s y
theorem ownsAt_iff {c l w s y} : OwnsAt c l w s y ↔ y = owns c l w s := owns_iff
/-- `getattr(self, n, None)` -/
def orNone (n : String) : M V := fun _ s => (.ok ((s.attrs (cs n)).getD .none), s)
def OrNone (n : String) (_ : World) (s : S) (y : R V) : Prop := OnSome (s.attrs (cs n)) (fun v => y = (.ok v, s)) (y = (.ok .none, s))
theorem orNone_iff {n w s y} : OrNone n w s y ↔ y = orNone n w s := by
  unfold OrNone orNone; cases s.attrs (cs n) with
  | some v => exact os_some
  | none => exact os_none
def badKey : X := typeX (cs "keywords must be strings")
/-- The pairs of a dict with their keys as names -/
def named : List (V × V) → Option (List (T × V)) | [] => some [] | (.str k, v) :: l => (named l).map ((k, v) :: ·) | _ :: _ => none
/-- `f(*args, **kwds)`: the mapping is taken first (DICT_MERGE), then the members of args; f is found not to be callable before a key that is no text is. -/
def callAll (n : Nat) (f args kwds : V) : M V := do
  let m ← Sc.mapOf kwds
  let l ← gather (noStar args) n args
  if known f = true then callK f l [] else onSome (pairsOf m) (fun p => onSome (named p) (fun k => callK f l k) (raise badKey)) (raise badShape)
def CallAll (n : Nat) (f args kwds : V) (w : World) (s : S) (y : R V) : Prop := Got (Sc.MapOf kwds w s) y fun m s => Got (Gathered (noStar args) n args w s) y fun l s =>
  (known f = true → CallK f l [] w s y) ∧ (¬known f = true → OnSome (pairsOf m) (fun p => OnSome (named p) (fun k => CallK f l k w s y) (y = (.error badKey, s))) (y = (.error badShape, s)))
theorem callAll_iff {n f args kwds w s y} : CallAll n f args kwds w s y ↔ y = callAll n f args kwds w s := by
  unfold CallAll callAll; simp only [bind_run]
  exact got_iff (fun _ => Sc.mapOf_iff) fun _ _ => got_iff (fun _ => gathered_iff) fun _ _ => by rw [ite_run]; exact if_iff callK_iff (onSome_iff (fun _ => onSome_iff (fun _ => callK_iff) Iff.rfl) Iff.rfl)
theorem callAll_le {n f a k} : Le (callAll n f a k) (callAll (n + 1) f a k) := le_bind (le_refl _) fun _ => le_bind gather_le fun _ => le_refl _
/-- Is v an int? An object is asked by isinstance. -/
def isInt (v : V) : M V := Xr.isA (numOf v).isSome v (cls "int") (return .bool true) (return .bool false)
def IsInt (v : V) (w : World) (s : S) (y : R V) : Prop := Xr.IsA (numOf v).isSome v (cls "int") w s y (fun s => y = (.ok (.bool true), s)) fun s => y = (.ok (.bool false), s)
theorem isInt_iff {v w s y} : IsInt v w s y ↔ y = isInt v w s := Xr.isA_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
/-- `callable(v)`: no value that is known is; an object is asked. -/
def canCall (v : V) : M V := if known v = true then return .bool false else call "callable" [v]
def CanCall (v : V) (w : World) (s : S) (y : R V) : Prop := (known v = true → y = (.ok (.bool false), s)) ∧ (¬known v = true → y = w.ask "callable" [v] s)
theorem canCall_iff {v w s y} : CanCall v w s y ↔ y = canCall v w s := by unfold canCall; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- `hasattr(v, n)`: no value that is known has one of the names that are asked for here; an object is asked. -/
def hasN (v : V) (n : String) : M V := if known v = true then return .bool false else call "hasattr" [v, st n]
def HasN (v : V) (n : String) (w : World) (s : S) (y : R V) : Prop := (known v = true → y = (.ok (.bool false), s)) ∧ (¬known v = true → y = w.ask "hasattr" [v, st n] s)
theorem hasN_iff {v n w s y} : HasN v n w s y ↔ y = hasN v n w s := by unfold hasN; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
open Lean Elab Tactic Meta in
/-- One step of a proof as `mp1`, with the clauses of this file -/
elab "mq1" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some (l, _) := t.consumeMData.iff? | throwError "no iff"
  let some c := l.headBeta.getAppFn.constName? | throwError "no head"
  if c == ``Tried then evalTactic (← `(tactic| first | (rw [tryK_run]; refine tried_iff (fun _ => ?_) (fun _ _ => ?_) fun _ _ => ?_) | (rw [try_run]; refine tried_iff (fun _ => ?_) (fun _ _ => ?_) fun _ _ => ?_)))
  else if c == ``Owns then evalTactic (← `(tactic| exact owns_iff))
  else if c == ``OwnsAt then evalTactic (← `(tactic| exact ownsAt_iff))
  else if c == ``ForL then evalTactic (← `(tactic| refine forL_iff fun _ _ _ _ => ?_))
  else if c == ``ForA then evalTactic (← `(tactic| refine forA_iff fun _ _ _ _ => ?_))
  else if c == ``LoopW then evalTactic (← `(tactic| refine loopW_iff (fun _ _ _ => ?_) _ _ _))
  else if c == ``Unpack3 then evalTactic (← `(tactic| ((try simp only [bind_run]); refine unpack3_iff fun _ _ _ _ => ?_)))
  else if c == ``Unpack5 then evalTactic (← `(tactic| ((try simp only [bind_run]); refine unpack5_iff fun _ _ => ?_)))
  else if c == ``AttrFirst then evalTactic (← `(tactic| refine attrFirst_iff ?_))
  else if c == ``ReadL then evalTactic (← `(tactic| ((try simp only [bind_run]); refine readL_iff fun _ => ?_)))
  else if c == ``SetTo then evalTactic (← `(tactic| exact setTo_iff))
  else if c == ``Sc.NeV then evalTactic (← `(tactic| exact neV_iff))
  else if c == ``NthAt then evalTactic (← `(tactic| exact nth_iff))
  else if c == ``ReplaceAny then evalTactic (← `(tactic| exact replaceAny_iff))
  else if c == ``SubAt then evalTactic (← `(tactic| exact sub_iff))
  else if c == ``ToIndex then evalTactic (← `(tactic| exact toIndex_iff))
  else if c == ``Sc.MapOf then evalTactic (← `(tactic| exact Sc.mapOf_iff))
  else if c == ``Sc.ItemAt then evalTactic (← `(tactic| exact Sc.itemAt_iff))
  else
    let n := c.getString!
    if n.endsWith "At" && c != ``LenAt && c != ``ListAt && c != ``CmpAt && c != ``ApplyAt && c != ``AddAt then
      let i := mkIdent (Name.mkSimple ((n.dropEnd 2).toString.decapitalize ++ "_iff"))
      evalTactic (← `(tactic| first | exact $i | mp1))
    else evalTactic (← `(tactic| mp1))
macro "mq" : tactic => `(tactic| repeat' mq1)
/-- One turn more changes nothing in what has come to an end. -/
macro "more" : tactic => `(tactic| repeat' first | with_reducible exact le_refl _ | exact gather_le | exact callAll_le | refine loopW_le (fun _ => ?_) _ _ | refine forL_le (fun _ _ => ?_) | refine forA_le (fun _ _ => ?_) | refine tryK_le (fun _ => ?_) (fun _ => ?_) | refine le_bind ?_ (fun _ => ?_) | refine le_onSome (fun _ => ?_) ?_ | refine le_ifV ?_ ?_ | refine le_ite ?_ ?_ | refine le_try (by decide) ?_ (fun _ => ?_))
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
