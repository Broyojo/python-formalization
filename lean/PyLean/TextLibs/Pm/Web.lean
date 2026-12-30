import PyLean.TextLibs.Pm.Sysv
import PyLean.TextLibs.Sv.Shelf
import Lean.Elab.Tactic

/-! Lib/webbrowser.py: the registry of browsers, BaseBrowser, GenericBrowser, BackgroundBrowser, UnixBrowser and Konqueror -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### What the functions share -/
/-- webbrowser.Error -/
def webX (t : T) : X := builtinX "Error" [] t
/-- A class of the module as a value -/
def classV (n : String) : V := V.list [cls "class", st n]
theorem class_asked (n : String) : known (classV n) = false ∧ ∀ v, listOf (V.list [classV n, v]) = some [classV n, v] := ⟨rfl, fun _ => rfl⟩
/-- `v == n` for a number n of the source -/
def eqI (v : V) (n : Int) : M V := if known v = true then return .bool (Dt.Ut.keyEq v (.int n)) else call "==" [v, .int n]
def EqI (v : V) (n : Int) (w : World) (s : S) (y : R V) : Prop := (known v = true → (Dt.Ut.KeyEq v (.int n) → y = (.ok (.bool true), s)) ∧ (¬Dt.Ut.KeyEq v (.int n) → y = (.ok (.bool false), s))) ∧ (¬known v = true → y = w.ask "==" [v, .int n] s)
theorem eqI_iff {v n w s y} : EqI v n w s y ↔ y = eqI v n w s := by
  unfold eqI; rw [ite_run]
  refine if_iff ?_ Iff.rfl
  simp only [Dt.Ut.keyEq_iff]
  cases Dt.Ut.keyEq v (.int n) <;> simp [pure_run]
/-- Two values that are known are equal as keys are, or they are bytes or a bytearray, one of each too, with the same members. -/
def SameV (a b : V) : Prop := Dt.Ut.KeyEq a b ∨ ∃ t, rawOf a = some t ∧ rawOf b = some t
def sameV (a b : V) : Bool := Dt.Ut.keyEq a b || ((rawOf a).isSome && decide (rawOf a = rawOf b))
theorem sameV_iff {a b} : SameV a b ↔ sameV a b = true := by
  unfold SameV sameV; rw [Dt.Ut.keyEq_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine or_congr Iff.rfl ⟨fun ⟨t, h, k⟩ => ⟨by rw [h]; rfl, by rw [h, k]⟩, fun ⟨h, k⟩ => ?_⟩
  obtain ⟨t, e⟩ := Option.isSome_iff_exists.1 h
  exact ⟨t, e, by rw [← k, e]⟩
/-- `a == b`; an object on one side is asked, that of the left before that of the right. -/
def eqV (a b : V) : M V := if known a = true ∧ known b = true then return .bool (sameV a b) else call "==" [a, b]
def EqV (a b : V) (w : World) (s : S) (y : R V) : Prop := (known a = true ∧ known b = true → (SameV a b → y = (.ok (.bool true), s)) ∧ (¬SameV a b → y = (.ok (.bool false), s))) ∧ (¬(known a = true ∧ known b = true) → y = w.ask "==" [a, b] s)
theorem eqV_iff {a b w s y} : EqV a b w s y ↔ y = eqV a b w s := by
  unfold eqV; rw [ite_run]
  refine if_iff ?_ Iff.rfl
  simp only [sameV_iff]
  cases sameV a b <;> simp [pure_run]
/-- `not v` -/
def notV (v : V) : M V := ifV v (return .bool false) (return .bool true)
def NotV (v : V) (w : World) (s : S) (y : R V) : Prop := IfV v w s y (fun s => y = (.ok (.bool false), s)) fun s => y = (.ok (.bool true), s)
theorem notV_iff {v w s y} : NotV v w s y ↔ y = notV v w s := ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
def isNone (v : V) : V := .bool (decide (v = .none))
/-- `l + v` for a list l that is made here -/
def catL (l : List V) (v : V) : M V := onSome (listOf v) (fun r => return V.list (l ++ r)) (if known v = true then raise (typeX (cs "can only concatenate list (not \"" ++ (kindOf v ++ cs "\") to list"))) else call "+" [V.list l, v])
def CatL (l : List V) (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (listOf v) (fun r => y = (.ok (V.list (l ++ r)), s)) ((known v = true → y = (.error (typeX (cs "can only concatenate list (not \"" ++ (kindOf v ++ cs "\") to list"))), s)) ∧ (¬known v = true → y = w.ask "+" [V.list l, v] s))
theorem catL_iff {l v w s y} : CatL l v w s y ↔ y = catL l v w s := onSome_iff (fun _ => Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
/-- `v.lstrip()` -/
def LeftOf (sp : Nat → Bool) (t u : T) : Prop := ∃ a, t = a ++ u ∧ (∀ c ∈ a, sp c = true) ∧ ∀ c, u.head? = some c → sp c = false
theorem leftOf_iff {sp t u} : LeftOf sp t u ↔ u = t.dropWhile sp := by
  constructor
  · rintro ⟨a, rfl, h, k⟩
    induction a with
    | nil => cases u with
      | nil => rfl
      | cons c u => rw [List.nil_append, List.dropWhile_cons_of_neg (by rw [k c rfl]; decide)]
    | cons c a ih => rw [List.cons_append, List.dropWhile_cons_of_pos (h c (List.mem_cons_self ..))]; exact ih fun d m => h d (List.mem_cons_of_mem _ m)
  · rintro rfl
    induction t with
    | nil => exact ⟨[], rfl, fun _ m => (by cases m), fun _ e => by cases e⟩
    | cons c t ih =>
      by_cases h : sp c = true
      · obtain ⟨a, e, h1, h2⟩ := ih
        rw [List.dropWhile_cons_of_pos h]
        exact ⟨c :: a, by rw [List.cons_append, ← e], fun d m => by rcases List.mem_cons.1 m with rfl | m; exact h; exact h1 d m, h2⟩
      · rw [List.dropWhile_cons_of_neg h]
        exact ⟨[], rfl, fun _ m => (by cases m), fun d e => by cases e; simpa using h⟩
def lstripE (v : V) : M V := onSome (textOf v) (fun t => return .str (t.dropWhile blankT)) (onSome (rawOf v) (fun t => return (if v = bytesV t then bytesV else arrayV) (t.dropWhile blankB)) (method "lstrip" v []))
def LstripE (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf v) (fun t => ∀ u, LeftOf blankT t u → y = (.ok (.str u), s)) (OnSome (rawOf v) (fun t => ∀ u, LeftOf blankB t u → y = (.ok ((if v = bytesV t then bytesV else arrayV) u), s)) (Method "lstrip" v [] [] w s y))
theorem lstripE_iff {v w s y} : LstripE v w s y ↔ y = lstripE v w s := onSome_iff (fun _ => by simp only [leftOf_iff, forall_eq]; exact Iff.rfl) (onSome_iff (fun _ => by simp only [leftOf_iff, forall_eq]; exact Iff.rfl) method_iff)
/-- `v.split()[0]` -/
def emptyL : X := builtinX "IndexError" ["LookupError"] (cs "list index out of range")
def splitFirst (v : V) : M V := onSome (textOf v) (fun t => match Po.words blankT t with | [] => raise emptyL | a :: _ => return .str a) <|
  onSome (rawOf v) (fun t => match Po.words blankB t with | [] => raise emptyL | a :: _ => return (if v = bytesV t then bytesV else arrayV) a) (do let l ← method "split" v []; nthM l 0)
def SplitFirst (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf v) (fun t => ∀ l, Po.Words blankT l t → (l = [] → y = (.error emptyL, s)) ∧ ∀ a r, l = a :: r → y = (.ok (.str a), s)) <|
  OnSome (rawOf v) (fun t => ∀ l, Po.Words blankB l t → (l = [] → y = (.error emptyL, s)) ∧ ∀ a r, l = a :: r → y = (.ok ((if v = bytesV t then bytesV else arrayV) a), s)) (Got (Method "split" v [] [] w s) y fun l s => NthAt l 0 w s y)
theorem splitFirst_iff {v w s y} : SplitFirst v w s y ↔ y = splitFirst v w s := by
  refine onSome_iff (fun t => ?_) (onSome_iff (fun t => ?_) (by rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => nth_iff))
  · simp only [Po.words_iff, forall_eq]
    cases Po.words blankT t with
    | nil => exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun _ _ e => by cases e⟩⟩
    | cons a r => exact ⟨fun q => q.2 a r rfl, fun q => ⟨fun e => (by cases e), fun _ _ e => by cases e; exact q⟩⟩
  · simp only [Po.words_iff, forall_eq]
    cases Po.words blankB t with
    | nil => exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun _ _ e => by cases e⟩⟩
    | cons a r => exact ⟨fun q => q.2 a r rfl, fun q => ⟨fun e => (by cases e), fun _ _ e => by cases e; exact q⟩⟩
/-- `[a.replace(k, u) for a in v]` -/
def repAll (n : Nat) (k : String) (u v : V) : M (List V) := forA v (fun a l => do let r ← replaceAny a (st k) u; return l ++ [r]) n []
def RepAll (n : Nat) (k : String) (u v : V) (w : World) (s : S) (y : R (List V)) : Prop := ForA v (fun a l s z => Got (ReplaceAny a (st k) u w s) z fun r s => z = (.ok (l ++ [r]), s)) n [] w s y
theorem repAll_iff {n k u v w s y} : RepAll n k u v w s y ↔ y = repAll n k u v w s := forA_iff fun _ _ _ _ => by rw [bind_run]; exact got_iff (fun _ => replaceAny_iff) fun _ _ => Iff.rfl
theorem repAll_le {n k u v} : Le (repAll n k u v) (repAll (n + 1) k u v) := forA_le fun _ _ => le_refl _
/-- `[a for a in l if a]` -/
def trues : List V → M (List V) | [] => return [] | a :: l => ifV a (do let r ← trues l; return a :: r) (trues l)
def Trues {β : Type} (w : World) (y : R β) : List V → List V → S → (List V → S → Prop) → Prop
  | [], a, s, K => K a s
  | x :: l, a, s, K => IfV x w s y (fun s => Trues w y l (a ++ [x]) s K) fun s => Trues w y l a s K
theorem trues_iff {β : Type} {w} {y : R β} : ∀ l a s (K : List V → S → Prop) (k : List V → S → R β), (∀ r s, K r s ↔ y = k r s) → (Trues w y l a s K ↔ y = Then (trues l w s) fun r s => k (a ++ r) s)
  | [], a, s, K, k, h => by unfold Trues trues; rw [pure_run, then_ok, List.append_nil]; exact h _ _
  | x :: l, a, s, K, k, h => by
    have e : Then (trues (x :: l) w s) (fun r s => k (a ++ r) s) = ifV x (do let r ← trues l; (fun _ s => k (a ++ [x] ++ r) s : M β)) (do let r ← trues l; (fun _ s => k (a ++ r) s : M β)) w s := by
      conv => lhs; unfold trues
      unfold ifV; simp only [ite_run]
      split
      · rfl
      · unfold ifM; simp only [bind_run, ite_run, then_ite, then_then, pure_run, then_ok, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
        repeat' split
        all_goals first | rfl | (simp only [bind_run, ite_run, then_ite, then_then, pure_run, then_ok])
    rw [e]; unfold Trues
    exact ifV_iff (fun s => trues_iff l _ s K k h) fun s => trues_iff l _ s K k h

theorem trues_iff' {β : Type} {w} {y : R β} {l s} {K : List V → S → Prop} {k : List V → S → R β} (h : ∀ r s, K r s ↔ y = k r s) : Trues w y l [] s K ↔ y = Then (trues l w s) k := trues_iff l [] s K k h

/-! ### `for x in v: ... return r` -/
def firstL (body : V → M (Option V)) : List V → M (Option V) | [] => return none | x :: l => do let r ← body x; if r = none then firstL body l else return r
def firstN (it : V) (body : V → M (Option V)) : Nat → M (Option V)
  | 0 => raise fuelX
  | n + 1 => fun w s => Else (w.ask "next" [it] s) ["StopIteration"] (fun _ s => (.ok none, s)) fun x s => (do let r ← body x; if r = none then firstN it body n else return r : M (Option V)) w s
def firstA (v : V) (body : V → M (Option V)) (n : Nat) : M (Option V) := onSome (seqOf v) (firstL body) (if known v = true then raise (noIter v) else do let it ← call "iter" [v]; firstN it body n)
/-- A list that the module holds: each step looks at the list as it is then, from the place i on. -/
def live (v : V) (body : V → M (Option V)) : Nat → Nat → M (Option V)
  | 0, _ => raise fuelX
  | n + 1, i => do let l ← heldAs listOf v; onSome l[i]? (fun x => do let r ← body x; if r = none then live v body n (i + 1) else return r) (return none)
/-- The first member for which the body returns ends the loop with this answer. -/
def FirstL (Body : V → S → R (Option V) → Prop) (y : R (Option V)) : List V → S → Prop
  | [], s => y = (.ok none, s)
  | x :: l, s => Got (Body x s) y fun r s => (r = none → FirstL Body y l s) ∧ (¬r = none → y = (.ok r, s))
def FirstN (it : V) (Body : V → S → R (Option V) → Prop) (w : World) (y : R (Option V)) : Nat → S → Prop
  | 0, s => y = (.error fuelX, s)
  | n + 1, s => Or (w.ask "next" [it] s) ["StopIteration"] y (fun _ s => y = (.ok none, s)) fun x s => Got (Body x s) y fun r s => (r = none → FirstN it Body w y n s) ∧ (¬r = none → y = (.ok r, s))
def FirstA (v : V) (Body : V → S → R (Option V) → Prop) (n : Nat) (w : World) (s : S) (y : R (Option V)) : Prop :=
  OnSome (seqOf v) (FirstL Body y · s) ((known v = true → y = (.error (noIter v), s)) ∧ (¬known v = true → On (w.ask "iter" [v] s) y fun it s => FirstN it Body w y n s))
def Live (v : V) (Body : V → S → R (Option V) → Prop) (y : R (Option V)) : Nat → Nat → S → Prop
  | 0, _, s => y = (.error fuelX, s)
  | n + 1, i, s => HeldAs listOf v s y fun l => OnSome l[i]? (fun x => Got (Body x s) y fun r s => (r = none → Live v Body y n (i + 1) s) ∧ (¬r = none → y = (.ok r, s))) (y = (.ok none, s))
theorem firstL_iff {Body : V → S → R (Option V) → Prop} {body w y} (h : ∀ x s z, Body x s z ↔ z = body x w s) : ∀ l s, FirstL Body y l s ↔ y = firstL body l w s
  | [], _ => Iff.rfl
  | x :: l, s => by unfold FirstL firstL; rw [bind_run]; exact got_iff (h x s) fun _ s => by rw [ite_run]; exact if_iff (firstL_iff h l s) Iff.rfl
theorem firstN_iff {it} {Body : V → S → R (Option V) → Prop} {body w y} (h : ∀ x s z, Body x s z ↔ z = body x w s) : ∀ n s, FirstN it Body w y n s ↔ y = firstN it body n w s
  | 0, _ => Iff.rfl
  | n + 1, s => or_iff (g := fun _ s => (.ok none, s)) (fun _ _ => Iff.rfl) fun _ _ => by rw [bind_run]; exact got_iff (h _ _) fun _ s => by rw [ite_run]; exact if_iff (firstN_iff h n s) Iff.rfl
theorem firstA_iff {v} {Body : V → S → R (Option V) → Prop} {body n w s y} (h : ∀ x s z, Body x s z ↔ z = body x w s) : FirstA v Body n w s y ↔ y = firstA v body n w s :=
  onSome_iff (fun _ => firstL_iff h _ _) (by rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => firstN_iff h _ _))
theorem live_iff {v} {Body : V → S → R (Option V) → Prop} {body w y} (h : ∀ x s z, Body x s z ↔ z = body x w s) : ∀ n i s, Live v Body y n i s ↔ y = live v body n i w s
  | 0, _, _ => Iff.rfl
  | n + 1, i, s => by
    unfold Live live; rw [bind_run]
    exact heldAs_iff fun _ => onSome_iff (fun _ => by rw [bind_run]; exact got_iff (h _ _) fun _ s => by rw [ite_run]; exact if_iff (live_iff h n _ s) Iff.rfl) Iff.rfl
theorem firstN_le {it} {b : V → M (Option V)} : ∀ n, Le (firstN it b n) (firstN it b (n + 1))
  | 0 => le_none _
  | n + 1 => le_else (p := fun w s => w.ask "next" [it] s) (by decide) (le_refl _) (fun _ => le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ite (firstN_le n) (le_refl _)
theorem firstA_le {v} {b : V → M (Option V)} {n} : Le (firstA v b n) (firstA v b (n + 1)) := le_onSome (fun _ => le_refl _) (le_ite (le_refl _) (le_bind (le_refl _) fun _ => firstN_le n))
theorem live_le {v} {b : V → M (Option V)} : ∀ n i, Le (live v b n i) (live v b (n + 1) i)
  | 0, _ => le_none _
  | n + 1, i => le_bind (le_refl _) fun _ => le_onSome (fun _ => le_bind (le_refl _) fun _ => le_ite (live_le n _) (le_refl _)) (le_refl _)

/-! ### The proofs that a law and its mirror say the same: one step for each part of a law -/
open Lean Elab Tactic Meta in
/-- One step: what stands at the head of the law chooses the lemma. -/
elab "wb1" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some (l, _) := t.consumeMData.iff? | throwError "no iff"
  let some c := l.headBeta.getAppFn.constName? | throwError "no head"
  let atom (n : String) : TacticM Unit := do evalTactic (← `(tactic| (exact $(mkIdent n.toName))))
  let atoms : List (Name × String) := [(``Method, "method_iff"), (``ReplaceAny, "replaceAny_iff"), (``EqT, "eqT_iff"), (``NthAt, "nth_iff"), (``EqI, "eqI_iff"), (``EqV, "eqV_iff"), (``NotV, "notV_iff"), (``CatL, "catL_iff"), (``LstripE, "lstripE_iff"), (``StripE, "stripE_iff"), (``SplitFirst, "splitFirst_iff"), (``RepAll, "repAll_iff"),
    (``StartsT, "startsT_iff"), (``IntE, "intE_iff"), (``ItemOfAt, "itemOf_iff"), (``CallK, "callK_iff"), (``LowerAt, "lower_iff"), (``HashK, "hashK_iff"), (``WriteTo, "writeTo_iff"), (``SliceD, "sliceD_iff"), (``HasWord, "hasWord_iff"), (``InSet, "inSet_iff"), (``EnvGet, "envGet_iff"), (``FromUtf8, "fromUtf8_iff"), (``Utf8Of, "utf8Of_iff"), (``Xs.InAt, "Xs.in_iff")]
  if let some n := atoms.lookup c then atom n
  else if c == ``On then evalTactic (← `(tactic| ((try simp only [bind_run]); refine on_iff fun _ _ => ?_)))
  else if c == ``Got then evalTactic (← `(tactic| ((try simp only [bind_run]); refine got_iff (fun _ => ?_) fun _ _ => ?_)))
  else if c == ``Glob then evalTactic (← `(tactic| ((try simp only [bind_run]); refine glob_iff fun _ => ?_)))
  else if c == ``Own then evalTactic (← `(tactic| ((try simp only [bind_run]); refine own_iff fun _ => ?_)))
  else if c == ``HeldAs then evalTactic (← `(tactic| ((try simp only [bind_run]); refine heldAs_iff fun _ => ?_)))
  else if c == ``Fmt then evalTactic (← `(tactic| ((try simp only [bind_run]); refine fmt_iff fun _ _ => ?_)))
  else if c == ``ReprV then evalTactic (← `(tactic| ((try simp only [bind_run]); refine reprV_iff _ _ _ _ fun _ _ => ?_)))
  else if c == ``IfV then evalTactic (← `(tactic| refine ifV_iff (fun _ => ?_) fun _ => ?_))
  else if c == ``OnSome then evalTactic (← `(tactic| refine onSome_iff (fun _ => ?_) ?_))
  else if c == ``Tried then evalTactic (← `(tactic| (rw [try_run]; refine tried_iff (fun _ => ?_) (fun _ _ => ?_) fun _ _ => ?_)))
  else if c == ``WithM then evalTactic (← `(tactic| refine withM_iff (fun _ _ => ?_) fun _ _ _ => ?_))
  else if c == ``And then evalTactic (← `(tactic| (rw [ite_run]; refine if_iff ?_ ?_)))
  else if c == ``Eq then evalTactic (← `(tactic| exact Iff.rfl))
  else
    let n := mkIdent (Name.mkSimple (c.getString!.decapitalize ++ "_iff"))
    evalTactic (← `(tactic| first | exact $n | exact $n _ _))
macro "wb" : tactic => `(tactic| repeat' wb1)

/-! ### register (:25-38) and get (:41-69) -/
/-- `if _tryorder is None: register_standard_browsers()` -/
def ready1 : M V := do let t ← glob "_tryorder"; if t = .none then call "register_standard_browsers" else return .none
def Ready1 (w : World) (s : S) (y : R V) : Prop := Glob s "_tryorder" y fun t => (t = .none → y = w.ask "register_standard_browsers" [] s) ∧ (¬t = .none → y = (.ok .none, s))
theorem ready1_iff {w s y} : Ready1 w s y ↔ y = ready1 w s := by unfold Ready1 ready1; wb
/-- The same with a look before the lock is taken and one behind it -/
def ready : M V := do let t ← glob "_tryorder"; if t = .none then (do let k ← glob "_lock"; withM (return .none) k fun _ => ready1) else return .none
def Ready (w : World) (s : S) (y : R V) : Prop := Glob s "_tryorder" y fun t => (t = .none → Glob s "_lock" y fun k => WithM (fun s x => x = (.ok .none, s)) k (fun _ s x => Ready1 w s x) w s y) ∧ (¬t = .none → y = (.ok .none, s))
theorem ready_iff {w s y} : Ready w s y ↔ y = ready w s := by
  unfold Ready ready; wb
/-- `_browsers[x.lower()]`; a missing key is a KeyError, which each caller catches. -/
def brow (x : V) : M V := do
  let d ← glob "_browsers"
  let k ← lowerM x
  let _ ← hashK k
  let l ← heldAs pairsOf d
  fun _ s => match findBy (sameKey s k) l with | some v => (.ok v, s) | none => (.error (builtinX "KeyError" ["LookupError"]), s)
def Brow (x : V) (w : World) (s : S) (y : R V) : Prop := Glob s "_browsers" y fun d => Got (LowerAt x w s) y fun k s => Got (HashK k w s) y fun _ s => HeldAs pairsOf d s y fun l => FindBy (SameKey s k) l (fun v => y = (.ok v, s)) (y = (.error (builtinX "KeyError" ["LookupError"]), s))
theorem brow_iff {x w s y} : Brow x w s y ↔ y = brow x w s := by
  unfold Brow brow; simp only [bind_run]
  exact glob_iff fun _ => got_iff (fun _ => lower_iff) fun _ _ => got_iff (fun _ => hashK_iff) fun _ s => heldAs_iff fun l => findBy_iff sameKey_iff (p := fun v => (.ok v, s)) (q := (.error (builtinX "KeyError" ["LookupError"]), s)) (fun _ => Iff.rfl) Iff.rfl l
/-- `_browsers[x.lower()] = v` -/
def putBrow (x v : V) : M V := do
  let d ← glob "_browsers"
  let k ← lowerM x
  let _ ← hashK k
  let l ← heldAs pairsOf d
  fun w s => writeTo d (dictV (storeBy (sameKey s k) k v l)) w s
def PutBrow (x v : V) (w : World) (s : S) (y : R V) : Prop := Glob s "_browsers" y fun d => Got (LowerAt x w s) y fun k s => Got (HashK k w s) y fun _ s => HeldAs pairsOf d s y fun l => ∀ r, StoreBy (SameKey s k) l k v r → WriteTo d (dictV r) s y
theorem putBrow_iff {x v w s y} : PutBrow x v w s y ↔ y = putBrow x v w s := by
  unfold PutBrow putBrow; simp only [bind_run]
  exact glob_iff fun _ => got_iff (fun _ => lower_iff) fun _ _ => got_iff (fun _ => hashK_iff) fun _ s => heldAs_iff fun l => by rw [all_storeBy]; exact writeTo_iff
/-- `_tryorder.insert(0, v)` and `_tryorder.append(v)`: the list itself is changed. -/
def orderPut (front : Bool) (v : V) : M V := do
  let t ← glob "_tryorder"
  if t = .none then raise (attrX .none (if front = true then "insert" else "append")) else do
    let l ← heldAs listOf t
    writeTo t (V.list (if front = true then v :: l else l ++ [v]))
def OrderPut (front : Bool) (v : V) (s : S) (y : R V) : Prop := Glob s "_tryorder" y fun t => (t = .none → y = (.error (attrX .none (if front = true then "insert" else "append")), s)) ∧ (¬t = .none → HeldAs listOf t s y fun l => WriteTo t (V.list (if front = true then v :: l else l ++ [v])) s y)
theorem orderPut_iff {f v w s y} : OrderPut f v s y ↔ y = orderPut f v w s := by unfold OrderPut orderPut; wb
/-- `preferred or (_os_preferred_browser and f'{name}.desktop' == _os_preferred_browser)` -/
def isFront (name preferred : V) : M V := ifV preferred (return .bool true) do
  let o ← glob "_os_preferred_browser"
  ifV o (do let t ← fmt name; let o ← glob "_os_preferred_browser"; eqV (.str (t ++ cs ".desktop")) o) (return .bool false)
def IsFront (name preferred : V) (w : World) (s : S) (y : R V) : Prop := IfV preferred w s y (fun s => y = (.ok (.bool true), s)) fun s => Glob s "_os_preferred_browser" y fun o => IfV o w s y (fun s => Fmt name w s y fun t s => Glob s "_os_preferred_browser" y fun o => EqV (.str (t ++ cs ".desktop")) o w s y) fun s => y = (.ok (.bool false), s)
theorem isFront_iff {a b w s y} : IsFront a b w s y ↔ y = isFront a b w s := by unfold IsFront isFront; wb
def register (name klass : V) (inst preferred : O) : M V := do
  let k ← glob "_lock"
  withM (return .none) k fun _ => do
    let _ ← ready1
    let _ ← putBrow name (V.list [klass, dflt inst .none])
    let f ← isFront name (dflt preferred (.bool false))
    let _ ← ifV f (orderPut true name) (orderPut false name)
    return .none
/-- Under the lock: the browsers of the system first when nothing is registered, then the pair under the small name, then the name at the front of the order for a preferred one or for that of the system, else at its end -/
def RegisterAt (name klass : V) (inst preferred : O) (w : World) (s : S) (y : R V) : Prop := ∀ i, Arg inst .none i → ∀ p, Arg preferred (.bool false) p → Glob s "_lock" y fun k => WithM (fun s x => x = (.ok .none, s)) k (fun _ s x => Got (Ready1 w s) x fun _ s =>
  Got (PutBrow name (V.list [klass, i]) w s) x fun _ s => Got (IsFront name p w s) x fun f s => Got (fun z => IfV f w s z (fun s => OrderPut true name s z) fun s => OrderPut false name s z) x fun _ s => x = (.ok .none, s)) w s y
theorem register_iff {a b i p w s y} : RegisterAt a b i p w s y ↔ y = register a b i p w s := by
  unfold RegisterAt register; simp only [arg_all]
  wb
def someM (m : M V) : M (Option V) := do let r ← m; return some r
/-- One browser of the loop: none when it goes on -/
def getOne (browser : V) : M (Option V) := do
  let h ← hasWord "%s" browser
  ifV h (do
    let l ← call "shlex.split" [browser]
    let c ← itemOf l (.int (-1))
    let e ← eqT c "&"
    ifV e (do let i ← sliceD l "[:-1]" "slice(None, -1, None)" List.dropLast; let r ← call "BackgroundBrowser" [i]; return some r) (do let r ← call "GenericBrowser" [l]; return some r)) (do
    let c ← tryX (brow browser) ["KeyError"] fun _ => call "_synthesize" [browser]
    let i ← nthM c 1
    if ¬i = .none then (do let i ← nthM c 1; return some i) else do
      let k ← nthM c 0
      if ¬k = .none then (do let k ← nthM c 0; let r ← callK k [] []; return some r) else return none)
def GetOne (browser : V) (w : World) (s : S) (y : R (Option V)) : Prop := Got (HasWord "%s" browser w s) y fun h s => IfV h w s y
  (fun s => On (w.ask "shlex.split" [browser] s) y fun l s => Got (ItemOfAt l (.int (-1)) w s) y fun c s => Got (EqT c "&" w s) y fun e s => IfV e w s y
    (fun s => Got (SliceD l "[:-1]" "slice(None, -1, None)" List.dropLast w s) y fun i s => On (w.ask "BackgroundBrowser" [i] s) y fun r s => y = (.ok (some r), s)) fun s => On (w.ask "GenericBrowser" [l] s) y fun r s => y = (.ok (some r), s)) fun s =>
  Got (fun z => Tried (Brow browser w s) ["KeyError"] z (fun _ s => z = w.ask "_synthesize" [browser] s) fun v s => z = (.ok v, s)) y fun c s => Got (NthAt c 1 w s) y fun i s =>
    (¬i = .none → Got (NthAt c 1 w s) y fun i s => y = (.ok (some i), s)) ∧ (¬¬i = .none → Got (NthAt c 0 w s) y fun k s =>
      (¬k = .none → Got (NthAt c 0 w s) y fun k s => Got (CallK k [] [] w s) y fun r s => y = (.ok (some r), s)) ∧ (¬¬k = .none → y = (.ok none, s)))
theorem getOne_iff {b w s y} : GetOne b w s y ↔ y = getOne b w s := by
  unfold GetOne getOne; wb
def noBrowser : X := webX (cs "could not locate runnable browser")
def getB (n : Nat) (using_ : O) : M V := do
  let _ ← ready
  let r ← (if ¬dflt using_ .none = .none then firstL getOne [dflt using_ .none] else do let t ← glob "_tryorder"; if t = .none then raise (noIter .none) else live t getOne n 0)
  onSome r (fun r => return r) (raise noBrowser)
/-- The one that is asked for, or the order as it is at each step -/
def GetAt (n : Nat) (using_ : O) (w : World) (s : S) (y : R V) : Prop := ∀ u, Arg using_ .none u → Got (Ready w s) y fun _ s =>
  Got (fun z => (¬u = .none → FirstL (GetOne · w) z [u] s) ∧ (¬¬u = .none → Glob s "_tryorder" z fun t => (t = .none → z = (.error (noIter .none), s)) ∧ (¬t = .none → Live t (GetOne · w) z n 0 s))) y fun r s =>
  OnSome r (fun r => y = (.ok r, s)) (y = (.error (webX (cs "could not locate runnable browser")), s))
theorem getB_iff {n u w s y} : GetAt n u w s y ↔ y = getB n u w s := by
  unfold GetAt getB; simp only [arg_all]
  wb1
  · exact ready_iff
  wb1
  · wb1
    · exact firstL_iff (w := w) (body := getOne) (fun _ _ _ => getOne_iff) _ _
    · wb1; wb1
      · exact Iff.rfl
      · exact live_iff (w := w) (body := getOne) (fun _ _ _ => getOne_iff) _ _ _
  · wb
theorem getB_settled (u : O) : Settled fun n => getB n u := settled fun n => le_bind (le_refl _) fun _ => le_bind (le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_ite (le_refl _) (live_le n _))) fun _ => le_refl _

/-! ### open (:76-96), open_new (:99-104) and open_new_tab (:107-112) -/
def openOne (url new autoraise name : V) : M (Option V) := do
  let b ← call "get" [name]
  let r ← method "open" b [url, new, autoraise]
  ifV r (return some (.bool true)) (return none)
def OpenOne (url new autoraise name : V) (w : World) (s : S) (y : R (Option V)) : Prop := On (w.ask "get" [name] s) y fun b s => Got (Method "open" b [url, new, autoraise] [] w s) y fun r s => IfV r w s y (fun s => y = (.ok (some (.bool true)), s)) fun s => y = (.ok none, s)
theorem openOne_iff {a b c d w s y} : OpenOne a b c d w s y ↔ y = openOne a b c d w s := by unfold OpenOne openOne; wb
def openB (n : Nat) (url : V) (new autoraise : O) : M V := do
  let _ ← ready
  let t ← glob "_tryorder"
  let r ← (if t = .none then raise (noIter .none) else live t (openOne url (dflt new (.int 0)) (dflt autoraise (.bool true))) n 0)
  onSome r (fun r => return r) (return .bool false)
def OpenAt (n : Nat) (url : V) (new autoraise : O) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg new (.int 0) m → ∀ a, Arg autoraise (.bool true) a → Got (Ready w s) y fun _ s => Glob s "_tryorder" y fun t =>
  Got (fun z => (t = .none → z = (.error (noIter .none), s)) ∧ (¬t = .none → Live t (OpenOne url m a · w) z n 0 s)) y fun r s => OnSome r (fun r => y = (.ok r, s)) (y = (.ok (.bool false), s))
theorem openB_iff {n u m a w s y} : OpenAt n u m a w s y ↔ y = openB n u m a w s := by
  unfold OpenAt openB; simp only [arg_all]
  wb1
  · exact ready_iff
  wb1; wb1
  · wb1
    · exact Iff.rfl
    · exact live_iff (w := w) (body := openOne u (dflt m (.int 0)) (dflt a (.bool true))) (fun _ _ _ => openOne_iff) _ _ _
  · wb
theorem openB_settled (u : V) (m a : O) : Settled fun n => openB n u m a := settled fun n => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_ite (le_refl _) (live_le n _)) fun _ => le_refl _
def openNew (url : V) : M V := call "open" [url, .int 1]
def OpenNewAt (url : V) (w : World) (s : S) (y : R V) : Prop := y = w.ask "open" [url, .int 1] s
theorem openNew_iff {u w s y} : OpenNewAt u w s y ↔ y = openNew u w s := Iff.rfl
def openTab (url : V) : M V := call "open" [url, .int 2]
def OpenTabAt (url : V) (w : World) (s : S) (y : R V) : Prop := y = w.ask "open" [url, .int 2] s
theorem openTab_iff {u w s y} : OpenTabAt u w s y ↔ y = openTab u w s := Iff.rfl

/-! ### _synthesize (:115-144) -/
def noPair : V := V.list [.none, .none]
def synthesize (browser : V) (preferred : O) : M V := do
  let c ← splitFirst browser
  let p ← call "shutil.which" [c]
  ifV p (do
    let name ← call "os.path.basename" [c]
    let r ← tryX (do let v ← brow name; return some v) ["KeyError"] fun _ => return none
    onSome r (fun command => do
      let i ← nthM command 1
      let same ← ifV i (do let l ← lowerM name; let b ← method ".basename" i []; eqV l b) (return .bool false)
      ifV same (do
        let _ ← call "import" [st "copy"]
        let i ← call "copy.copy" [i]
        let _ ← call "setattr" [i, st "name", browser]
        let b ← call "os.path.basename" [browser]
        let _ ← call "setattr" [i, st "basename", b]
        let _ ← call "register" [browser, .none] [(cs "instance", i), (cs "preferred", dflt preferred (.bool false))]
        return V.list [.none, i]) (return noPair)) (return noPair)) (return noPair)
def SynthesizeAt (browser : V) (preferred : O) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg preferred (.bool false) d → Got (SplitFirst browser w s) y fun c s => On (w.ask "shutil.which" [c] s) y fun p s => IfV p w s y
  (fun s => On (w.ask "os.path.basename" [c] s) y fun name s => Got (fun z => Tried (fun x : R (Option V) => Got (Brow name w s) x fun v s => x = (.ok (some v), s)) ["KeyError"] z (fun _ s => z = (.ok none, s)) fun v s => z = (.ok v, s)) y fun r s => OnSome r
    (fun command => Got (NthAt command 1 w s) y fun i s => Got (fun z => IfV i w s z (fun s => Got (LowerAt name w s) z fun l s => Got (Method ".basename" i [] [] w s) z fun b s => EqV l b w s z) fun s => z = (.ok (.bool false), s)) y fun same s => IfV same w s y
      (fun s => On (w.ask "import" [st "copy"] s) y fun _ s => On (w.ask "copy.copy" [i] s) y fun i s => On (w.ask "setattr" [i, st "name", browser] s) y fun _ s => On (w.ask "os.path.basename" [browser] s) y fun b s => On (w.ask "setattr" [i, st "basename", b] s) y fun _ s =>
        On (w.ask "register" [browser, .none] s [(cs "instance", i), (cs "preferred", d)]) y fun _ s => y = (.ok (V.list [.none, i]), s)) fun s => y = (.ok (V.list [.none, .none]), s))
    (y = (.ok (V.list [.none, .none]), s))) fun s => y = (.ok (V.list [.none, .none]), s)
theorem synthesize_iff {b p w s y} : SynthesizeAt b p w s y ↔ y = synthesize b p w s := by
  unfold SynthesizeAt synthesize; simp only [arg_all]; wb

/-! ### BaseBrowser (:149-171) -/
def baseInit (name : O) : M V := keep [("self.name", dflt name (st "")), ("self.basename", dflt name (st ""))]
def BaseInitAt (name : O) (_ : World) (s : S) (y : R V) : Prop := ∀ v, Arg name (st "") v → y = (.ok .none, told [("self.name", v), ("self.basename", v)] s)
theorem baseInit_iff {a w s y} : BaseInitAt a w s y ↔ y = baseInit a w s := by unfold BaseInitAt; simp only [arg_all]; exact Iff.rfl
/-- The arguments are not looked at. -/
def baseOpen (_ : V) (_ _ : O) : M V := raise (builtinX "NotImplementedError" ["RuntimeError"])
def BaseOpenAt (_ : V) (_ _ : O) (_ : World) (s : S) (y : R V) : Prop := y = (.error (builtinX "NotImplementedError" ["RuntimeError"]), s)
theorem baseOpen_iff {a b c w s y} : BaseOpenAt a b c w s y ↔ y = baseOpen a b c w s := Iff.rfl
def baseNew (url : V) : M V := call "self.open" [url, .int 1]
def BaseNewAt (url : V) (w : World) (s : S) (y : R V) : Prop := y = w.ask "self.open" [url, .int 1] s
theorem baseNew_iff {u w s y} : BaseNewAt u w s y ↔ y = baseNew u w s := Iff.rfl
def baseTab (url : V) : M V := call "self.open" [url, .int 2]
def BaseTabAt (url : V) (w : World) (s : S) (y : R V) : Prop := y = w.ask "self.open" [url, .int 2] s
theorem baseTab_iff {u w s y} : BaseTabAt u w s y ↔ y = baseTab u w s := Iff.rfl
def checkUrl (url : V) : M V := do
  let b ← ifV url (do let l ← lstripE url; startsT "-" l) (return .bool false)
  ifV b (do let t ← reprV url; raise (builtinX "ValueError" [] (cs "Invalid URL (leading dash disallowed): " ++ t))) (return .none)
/-- A url whose first character that is no blank is a dash is refused with its repr. -/
def CheckUrlAt (url : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => IfV url w s z (fun s => Got (LstripE url w s) z fun l s => StartsT "-" l w s z) fun s => z = (.ok (.bool false), s)) y fun b s =>
  IfV b w s y (fun s => ReprV w y url s fun t s => y = (.error (builtinX "ValueError" [] (cs "Invalid URL (leading dash disallowed): " ++ t)), s)) fun s => y = (.ok .none, s)
theorem checkUrl_iff {u w s y} : CheckUrlAt u w s y ↔ y = checkUrl u w s := by unfold CheckUrlAt checkUrl; wb

/-! ### GenericBrowser (:174-200) and BackgroundBrowser (:203-220) -/
/-- isinstance(v, str), also for an instance of a subclass, whose text the state has -/
def textual (v : V) (s : S) : Prop := (textIn v s).isSome = true
instance {v s} : Decidable (textual v s) := by unfold textual; infer_instance
def genericInit (name : V) : M V := fun w s => (if textual name s then (do
    let _ ← keep [("self.name", name), ("self.args", V.list [st "%s"])]
    let b ← call "os.path.basename" [name]
    keep [("self.basename", b)]) else do
    let n ← nthM name 0
    let _ ← keep [("self.name", n)]
    let a ← sliceD name "[1:]" "slice(1, None, None)" (List.drop 1)
    let _ ← keep [("self.args", a)]
    let n ← ownA "self.name" "GenericBrowser"
    let b ← call "os.path.basename" [n]
    keep [("self.basename", b)] : M V) w s
def GenericInitAt (name : V) (w : World) (s : S) (y : R V) : Prop :=
  (textual name s → On (w.ask "os.path.basename" [name] (told [("self.name", name), ("self.args", V.list [st "%s"])] s)) y fun b s => y = (.ok .none, told [("self.basename", b)] s)) ∧
  (¬textual name s → Got (NthAt name 0 w s) y fun n s => Got (SliceD name "[1:]" "slice(1, None, None)" (List.drop 1) w (told [("self.name", n)] s)) y fun a s => Own (told [("self.args", a)] s) "self.name" "GenericBrowser" y fun n => On (w.ask "os.path.basename" [n] (told [("self.args", a)] s)) y fun b s => y = (.ok .none, told [("self.basename", b)] s))
theorem genericInit_iff {a w s y} : GenericInitAt a w s y ↔ y = genericInit a w s := by
  unfold GenericInitAt genericInit; rw [ite_run]
  refine if_iff ?_ ?_
  · simp only [bind_run]; exact on_iff fun _ _ => Iff.rfl
  · show _ ↔ y = Then (nthM a 0 w s) fun n s => Then (sliceD a "[1:]" "slice(1, None, None)" (List.drop 1) w (told [("self.name", n)] s)) fun l s => Then (ownA "self.name" "GenericBrowser" w (told [("self.args", l)] s)) fun n s =>
      Then (w.ask "os.path.basename" [n] s) fun b s => ((.ok .none, told [("self.basename", b)] s) : R V)
    exact got_iff (fun _ => nth_iff) fun _ _ => got_iff (fun _ => sliceD_iff) fun _ _ => own_iff fun _ => on_iff fun _ _ => Iff.rfl
/-- `[self.name] + [arg.replace("%s", url) for arg in self.args]` -/
def cmdline (n : Nat) (c : String) (url : V) : M V := do let a ← ownA "self.name" c; let l ← ownA "self.args" c; let r ← repAll n "%s" url l; return V.list (a :: r)
def Cmdline (n : Nat) (c : String) (url : V) (w : World) (s : S) (y : R V) : Prop := Own s "self.name" c y fun a => Own s "self.args" c y fun l => Got (RepAll n "%s" url l w s) y fun r s => y = (.ok (V.list (a :: r)), s)
theorem cmdline_iff {n c u w s y} : Cmdline n c u w s y ↔ y = cmdline n c u w s := by unfold Cmdline cmdline; wb
theorem cmdline_le {n c u} : Le (cmdline n c u) (cmdline (n + 1) c u) := le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind repAll_le fun _ => le_refl _
/-- `sys.audit("webbrowser.open", url); self._check_url(url)` -/
def audited (url : V) : M V := do let _ ← call "sys.audit" [st "webbrowser.open", url]; call "self._check_url" [url]
def Audited (url : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "sys.audit" [st "webbrowser.open", url] s) y fun _ s => y = w.ask "self._check_url" [url] s
theorem audited_iff {u w s y} : Audited u w s y ↔ y = audited u w s := by unfold Audited audited; wb
/-- `sys.platform[:3] == 'win'`, for a platform that is a text: Popen has no other arguments there. -/
def popen (cmd : V) (kw : List (T × V)) : M V := do let p ← glob "sys.platform"; onSome (textOf p) (fun t => if t.take 3 = cs "win" then call "subprocess.Popen" [cmd] else call "subprocess.Popen" [cmd] kw) (raise badShape)
def Popen (cmd : V) (kw : List (T × V)) (w : World) (s : S) (y : R V) : Prop := Glob s "sys.platform" y fun p => OnSome (textOf p) (fun t => (t.take 3 = cs "win" → y = w.ask "subprocess.Popen" [cmd] s) ∧ (¬t.take 3 = cs "win" → y = w.ask "subprocess.Popen" [cmd] s kw)) (y = (.error badShape, s))
theorem popen_iff {c k w s y} : Popen c k w s y ↔ y = popen c k w s := by unfold Popen popen; wb
def genericOpen (n : Nat) (url : V) (_ _ : O) : M V := do
  let _ ← audited url
  let c ← cmdline n "GenericBrowser" url
  tryX (do let p ← popen c [(cs "close_fds", .bool true)]; let r ← method "wait" p []; notV r) ["OSError"] fun _ => return .bool false
/-- The program runs to its end: True for the answer 0 of wait(), False for another one and for an OSError. new and autoraise are not looked at. -/
def GenericOpenAt (n : Nat) (url : V) (_ _ : O) (w : World) (s : S) (y : R V) : Prop := Got (Audited url w s) y fun _ s => Got (Cmdline n "GenericBrowser" url w s) y fun c s =>
  Tried (fun z => Got (Popen c [(cs "close_fds", .bool true)] w s) z fun p s => Got (Method "wait" p [] [] w s) z fun r s => NotV r w s z) ["OSError"] y (fun _ s => y = (.ok (.bool false), s)) fun r s => y = (.ok r, s)
theorem genericOpen_iff {n u a b w s y} : GenericOpenAt n u a b w s y ↔ y = genericOpen n u a b w s := by
  unfold GenericOpenAt genericOpen; wb
theorem genericOpen_settled (u : V) (a b : O) : Settled fun n => genericOpen n u a b := settled fun _ => le_bind (le_refl _) fun _ => le_bind cmdline_le fun _ => le_refl _
def backgroundOpen (n : Nat) (url : V) (_ _ : O) : M V := do
  let c ← cmdline n "BackgroundBrowser" url
  let _ ← audited url
  tryX (do let p ← popen c [(cs "close_fds", .bool true), (cs "start_new_session", .bool true)]; let r ← method "poll" p []; return isNone r) ["OSError"] fun _ => return .bool false
/-- The command is made before the audit and the check; the answer is whether the program still runs. -/
def BackgroundOpenAt (n : Nat) (url : V) (_ _ : O) (w : World) (s : S) (y : R V) : Prop := Got (Cmdline n "BackgroundBrowser" url w s) y fun c s => Got (Audited url w s) y fun _ s =>
  Tried (fun z => Got (Popen c [(cs "close_fds", .bool true), (cs "start_new_session", .bool true)] w s) z fun p s => Got (Method "poll" p [] [] w s) z fun r s => z = (.ok (.bool (decide (r = .none))), s)) ["OSError"] y (fun _ s => y = (.ok (.bool false), s)) fun r s => y = (.ok r, s)
theorem backgroundOpen_iff {n u a b w s y} : BackgroundOpenAt n u a b w s y ↔ y = backgroundOpen n u a b w s := by
  unfold BackgroundOpenAt backgroundOpen; wb
theorem backgroundOpen_settled (u : V) (a b : O) : Settled fun n => backgroundOpen n u a b := settled fun _ => le_bind cmdline_le fun _ => le_refl _

/-! ### UnixBrowser (:223-302) -/
def devnull : V := cls "subprocess.DEVNULL"
def raiseOpt (remote autoraise : V) : M (List V) := ifV remote (do
    let o ← ownA "self.raise_opts" "UnixBrowser"
    ifV o (do
      let a ← intE autoraise
      let o ← ownA "self.raise_opts" "UnixBrowser"
      let p ← itemOf o a
      ifV p (return [p]) (return [])) (return [])) (return [])
def RaiseOpt (remote autoraise : V) (w : World) (s : S) (y : R (List V)) : Prop := IfV remote w s y (fun s => Own s "self.raise_opts" "UnixBrowser" y fun o => IfV o w s y (fun s => Got (IntE autoraise w s) y fun a s => Own s "self.raise_opts" "UnixBrowser" y fun o =>
  Got (ItemOfAt o a w s) y fun p s => IfV p w s y (fun s => y = (.ok [p], s)) fun s => y = (.ok [], s)) fun s => y = (.ok [], s)) fun s => y = (.ok [], s)
theorem raiseOpt_iff {a b w s y} : RaiseOpt a b w s y ↔ y = raiseOpt a b w s := by unfold RaiseOpt raiseOpt; wb
def invoke (args remote autoraise : V) (_ : O) : M V := do
  let o ← raiseOpt remote autoraise
  let a ← ownA "self.name" "UnixBrowser"
  let c ← catL (a :: o) args
  let q ← ifV remote (return devnull) (do let b ← ownA "self.background" "UnixBrowser"; ifV b (return devnull) (return .none))
  let r ← ownA "self.redirect_stdout" "UnixBrowser"
  let out ← ifV r (return q) (return .none)
  let p ← call "subprocess.Popen" [c] [(cs "close_fds", .bool true), (cs "stdin", q), (cs "stdout", out), (cs "stderr", q), (cs "start_new_session", .bool true)]
  ifV remote (tryX (do let r ← method "wait" p [.int 5]; notV r) ["TimeoutExpired"] fun _ => return .bool true) (do
    let b ← ownA "self.background" "UnixBrowser"
    ifV b (do let r ← method "poll" p []; if r = .none then return .bool true else return .bool false) (do let r ← method "wait" p []; notV r))
/-- The option for raising the window is taken for a remote call only. Input and output go to DEVNULL for a remote call and for a browser in the background, where redirect_stdout can leave the output. A remote call is waited for 5 seconds, and one that lasts longer has succeeded. url is not looked at. -/
def InvokeAt (args remote autoraise : V) (_ : O) (w : World) (s : S) (y : R V) : Prop := Got (RaiseOpt remote autoraise w s) y fun o s => Own s "self.name" "UnixBrowser" y fun a => Got (CatL (a :: o) args w s) y fun c s =>
  Got (fun z => IfV remote w s z (fun s => z = (.ok (cls "subprocess.DEVNULL"), s)) fun s => Own s "self.background" "UnixBrowser" z fun b => IfV b w s z (fun s => z = (.ok (cls "subprocess.DEVNULL"), s)) fun s => z = (.ok .none, s)) y fun q s =>
  Own s "self.redirect_stdout" "UnixBrowser" y fun r => Got (fun z => IfV r w s z (fun s => z = (.ok q, s)) fun s => z = (.ok .none, s)) y fun out s =>
  On (w.ask "subprocess.Popen" [c] s [(cs "close_fds", .bool true), (cs "stdin", q), (cs "stdout", out), (cs "stderr", q), (cs "start_new_session", .bool true)]) y fun p s => IfV remote w s y
    (fun s => Tried (fun z => Got (Method "wait" p [.int 5] [] w s) z fun r s => NotV r w s z) ["TimeoutExpired"] y (fun _ s => y = (.ok (.bool true), s)) fun r s => y = (.ok r, s)) fun s =>
    Own s "self.background" "UnixBrowser" y fun b => IfV b w s y (fun s => Got (Method "poll" p [] [] w s) y fun r s => (r = .none → y = (.ok (.bool true), s)) ∧ (¬r = .none → y = (.ok (.bool false), s))) fun s => Got (Method "wait" p [] [] w s) y fun r s => NotV r w s y
theorem invoke_iff {a b c d w s y} : InvokeAt a b c d w s y ↔ y = invoke a b c d w s := by
  unfold InvokeAt invoke; wb
def actionOf (new : V) : M V := do
  let e ← eqI new 0
  ifV e (ownA "self.remote_action" "UnixBrowser") (do
    let e ← eqI new 1
    ifV e (ownA "self.remote_action_newwin" "UnixBrowser") (do
      let e ← eqI new 2
      ifV e (do let t ← ownA "self.remote_action_newtab" "UnixBrowser"; if t = .none then ownA "self.remote_action_newwin" "UnixBrowser" else ownA "self.remote_action_newtab" "UnixBrowser")
        (do let t ← fmt new; raise (webX (cs "Bad 'new' parameter to open(); expected 0, 1, or 2, got " ++ t)))))
def ActionOf (new : V) (w : World) (s : S) (y : R V) : Prop := Got (EqI new 0 w s) y fun e s => IfV e w s y (fun s => Own s "self.remote_action" "UnixBrowser" y fun v => y = (.ok v, s)) fun s => Got (EqI new 1 w s) y fun e s =>
  IfV e w s y (fun s => Own s "self.remote_action_newwin" "UnixBrowser" y fun v => y = (.ok v, s)) fun s => Got (EqI new 2 w s) y fun e s => IfV e w s y
    (fun s => Own s "self.remote_action_newtab" "UnixBrowser" y fun t => (t = .none → Own s "self.remote_action_newwin" "UnixBrowser" y fun v => y = (.ok v, s)) ∧ (¬t = .none → Own s "self.remote_action_newtab" "UnixBrowser" y fun v => y = (.ok v, s))) fun s =>
    Fmt new w s y fun t s => y = (.error (webX (cs "Bad 'new' parameter to open(); expected 0, 1, or 2, got " ++ t)), s)
theorem own_last {n c w s} {y : R V} : (Own s n c y fun v => y = (.ok v, s)) ↔ y = ownA n c w s :=
  (own_iff (w := w) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) (by rcases ownA n c w s with ⟨_ | _, _⟩ <;> rfl)))
theorem actionOf_iff {a w s y} : ActionOf a w s y ↔ y = actionOf a w s := by
  unfold ActionOf actionOf
  repeat' (first | exact own_last | wb1)
/-- `[arg.replace("%action", action).replace("%s", url) for arg in self.remote_args]` -/
def remoteArgs (n : Nat) (action url v : V) : M (List V) := forA v (fun a l => do let r ← replaceAny a (st "%action") action; let r ← replaceAny r (st "%s") url; return l ++ [r]) n []
def RemoteArgs (n : Nat) (action url v : V) (w : World) (s : S) (y : R (List V)) : Prop := ForA v (fun a l s z => Got (ReplaceAny a (st "%action") action w s) z fun r s => Got (ReplaceAny r (st "%s") url w s) z fun r s => z = (.ok (l ++ [r]), s)) n [] w s y
theorem remoteArgs_iff {n a u v w s y} : RemoteArgs n a u v w s y ↔ y = remoteArgs n a u v w s := forA_iff fun _ _ _ _ => by wb
def unixOpen (n : Nat) (url : V) (new autoraise : O) : M V := do
  let _ ← call "sys.audit" [st "webbrowser.open", url]
  let a ← actionOf (dflt new (.int 0))
  let u ← replaceAny url (st "%action") a
  let _ ← call "self._check_url" [u]
  let v ← ownA "self.remote_args" "UnixBrowser"
  let l ← remoteArgs n a url v
  let l ← trues l
  let ok ← call "self._invoke" [V.list l, .bool true, dflt autoraise (.bool true), url]
  ifV ok (return .bool true) (do let v ← ownA "self.args" "UnixBrowser"; let l ← repAll n "%s" url v; call "self._invoke" [V.list l, .bool false, .bool false])
/-- The action is that of new. The url that is checked has the action in the place of %action, while the arguments get the action first and then the url as it is; empty ones are left out. When the remote call fails, the program is started with the plain arguments, and this answer is given as it is. -/
def UnixOpenAt (n : Nat) (url : V) (new autoraise : O) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg new (.int 0) m → ∀ r, Arg autoraise (.bool true) r → On (w.ask "sys.audit" [st "webbrowser.open", url] s) y fun _ s => Got (ActionOf m w s) y fun a s =>
  Got (ReplaceAny url (st "%action") a w s) y fun u s => On (w.ask "self._check_url" [u] s) y fun _ s => Own s "self.remote_args" "UnixBrowser" y fun v => Got (RemoteArgs n a url v w s) y fun l s => Trues w y l [] s fun l s =>
  On (w.ask "self._invoke" [V.list l, .bool true, r, url] s) y fun ok s => IfV ok w s y (fun s => y = (.ok (.bool true), s)) fun s => Own s "self.args" "UnixBrowser" y fun v => Got (RepAll n "%s" url v w s) y fun l s => y = w.ask "self._invoke" [V.list l, .bool false, .bool false] s
theorem unixOpen_iff {n u a b w s y} : UnixOpenAt n u a b w s y ↔ y = unixOpen n u a b w s := by
  unfold UnixOpenAt unixOpen; simp only [arg_all]
  wb
  refine trues_iff' fun _ _ => ?_
  wb
theorem unixOpen_settled (u : V) (a b : O) : Settled fun n => unixOpen n u a b := settled fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (forA_le fun _ _ => le_refl _) fun _ => le_bind (le_refl _) fun _ =>
  le_bind (le_refl _) fun _ => le_ifV (le_refl _) (le_bind (le_refl _) fun _ => le_bind repAll_le fun _ => le_refl _)

/-! ### Konqueror.open (:369-413) -/
def quiet3 : List (T × V) := [(cs "close_fds", .bool true), (cs "stdin", devnull), (cs "stdout", devnull), (cs "stderr", devnull)]
def quiet4 : List (T × V) := quiet3 ++ [(cs "start_new_session", .bool true)]
/-- `try: p = Popen(...) except OSError: pass` -/
def popenOr (l : List V) (kw : List (T × V)) : M (Option V) := tryX (do let p ← call "subprocess.Popen" [V.list l] kw; return some p) ["OSError"] fun _ => return none
def PopenOr (l : List V) (kw : List (T × V)) (w : World) (s : S) (y : R (Option V)) : Prop := Tried (fun z : R (Option V) => On (w.ask "subprocess.Popen" [V.list l] s kw) z fun p s => z = (.ok (some p), s)) ["OSError"] y (fun _ s => y = (.ok none, s)) fun r s => y = (.ok r, s)
theorem popenOr_iff {l k w s y} : PopenOr l k w s y ↔ y = popenOr l k w s := by unfold PopenOr popenOr; wb
def kfm (url : V) : M V := do
  let r ← popenOr [st "kfm", st "-d", url] quiet4
  onSome r (fun p => do let r ← method "poll" p []; return isNone r) (return .bool false)
def Kfm (url : V) (w : World) (s : S) (y : R V) : Prop := Got (PopenOr [st "kfm", st "-d", url] [(cs "close_fds", .bool true), (cs "stdin", cls "subprocess.DEVNULL"), (cs "stdout", cls "subprocess.DEVNULL"), (cs "stderr", cls "subprocess.DEVNULL"), (cs "start_new_session", .bool true)] w s) y fun r s =>
  OnSome r (fun p => Got (Method "poll" p [] [] w s) y fun r s => y = (.ok (.bool (decide (r = .none))), s)) (y = (.ok (.bool false), s))
theorem kfm_iff {u w s y} : Kfm u w s y ↔ y = kfm u w s := by
  unfold Kfm kfm; wb
def konqOpen (url : V) (new _autoraise : O) : M V := do
  let _ ← audited url
  let e ← eqI (dflt new (.int 0)) 2
  let a ← ifV e (return st "newTab") (return st "openURL")
  let r ← popenOr [st "kfmclient", a, url] quiet3
  onSome r (fun p => do let _ ← method "wait" p []; return .bool true) (do
    let r ← popenOr [st "konqueror", st "--silent", url] quiet4
    onSome r (fun p => do let r ← method "poll" p []; if r = .none then return .bool true else kfm url) (kfm url))
/-- kfmclient, whose answer is not looked at; then konqueror, when that cannot be started; then kfm, when konqueror cannot be started or has ended -/
def KonqOpenAt (url : V) (new _autoraise : O) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg new (.int 0) m → Got (Audited url w s) y fun _ s => Got (EqI m 2 w s) y fun e s => Got (fun z => IfV e w s z (fun s => z = (.ok (st "newTab"), s)) fun s => z = (.ok (st "openURL"), s)) y fun a s =>
  Got (PopenOr [st "kfmclient", a, url] [(cs "close_fds", .bool true), (cs "stdin", cls "subprocess.DEVNULL"), (cs "stdout", cls "subprocess.DEVNULL"), (cs "stderr", cls "subprocess.DEVNULL")] w s) y fun r s =>
  OnSome r (fun p => Got (Method "wait" p [] [] w s) y fun _ s => y = (.ok (.bool true), s))
    (Got (PopenOr [st "konqueror", st "--silent", url] [(cs "close_fds", .bool true), (cs "stdin", cls "subprocess.DEVNULL"), (cs "stdout", cls "subprocess.DEVNULL"), (cs "stderr", cls "subprocess.DEVNULL"), (cs "start_new_session", .bool true)] w s) y fun r s =>
      OnSome r (fun p => Got (Method "poll" p [] [] w s) y fun r s => (r = .none → y = (.ok (.bool true), s)) ∧ (¬r = .none → Kfm url w s y)) (Kfm url w s y))
theorem konqOpen_iff {u a b w s y} : KonqOpenAt u a b w s y ↔ y = konqOpen u a b w s := by
  unfold KonqOpenAt konqOpen; simp only [arg_all]
  repeat' (first | exact audited_iff | exact popenOr_iff | exact kfm_iff | wb1)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
