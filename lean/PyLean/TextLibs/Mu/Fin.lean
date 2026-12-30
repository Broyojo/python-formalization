import PyLean.TextLibs.Mu.Log

/-! Lib/multiprocessing/util.py: the registries, Finalize, _run_finalizers and the end of the process, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### A strict order: two sorted lists of the same members are the same -/
def ins {α : Type} (lt : α → α → Bool) (a : α) : List α → List α | [] => [a] | x :: l => if lt x a = true then x :: ins lt a l else a :: x :: l
def sorts {α : Type} (lt : α → α → Bool) : List α → List α | [] => [] | a :: l => ins lt a (sorts lt l)
theorem ins_mid {α : Type} {lt : α → α → Bool} (as : ∀ x y, lt x y = true → lt y x = false) {a : α} : ∀ {p q : List α}, (∀ x ∈ p, lt x a = true) → (∀ x ∈ q, lt a x = true) → ins lt a (p ++ q) = p ++ a :: q
  | [], [], _, _ => rfl
  | [], x :: q, _, h => by have := as _ _ (h x (List.mem_cons_self ..)); simp [ins, this]
  | x :: p, q, g, h => by simp [ins, g x (List.mem_cons_self ..), ins_mid as (fun y m => g y (List.mem_cons_of_mem _ m)) h]
theorem sorts_unique {α : Type} {lt : α → α → Bool} (as : ∀ x y, lt x y = true → lt y x = false) : ∀ {l r : List α}, r.Perm l → r.Pairwise (fun x y => lt x y = true) → sorts lt l = r
  | [], r, h, _ => by rw [List.perm_nil.1 h]; rfl
  | a :: l, r, h, g => by
    obtain ⟨p, q, e⟩ := List.append_of_mem (h.symm.subset (List.mem_cons_self ..)); subst e
    have h' : (p ++ q).Perm l := (List.perm_cons a).1 ((List.perm_middle.symm).trans h)
    have g' := List.pairwise_append.1 g
    have gq := List.pairwise_cons.1 g'.2.1
    have s := sorts_unique as h' (List.pairwise_append.2 ⟨g'.1, gq.2, fun x m y n => g'.2.2 x m y (List.mem_cons_of_mem _ n)⟩)
    unfold sorts; rw [s]; exact ins_mid as (fun x m => g'.2.2 x m a (List.mem_cons_self ..)) gq.1
theorem ins_perm {α : Type} {lt : α → α → Bool} {a : α} : ∀ {l : List α}, (ins lt a l).Perm (a :: l)
  | [] => .refl _
  | x :: l => by unfold ins; split; exact ((ins_perm (l := l)).cons x).trans (.swap ..); exact .refl _
theorem sorts_perm {α : Type} {lt : α → α → Bool} : ∀ {l : List α}, (sorts lt l).Perm l | [] => .refl _ | _ :: _ => ins_perm.trans (sorts_perm.cons _)
/-- The members in a strict order, or b when they have none -/
def ranked {α β : Type} (lt : α → α → Bool) (l : List α) (k : List α → β) (b : β) : β := if (sorts lt l).Pairwise (fun x y => lt x y = true) then k (sorts lt l) else b
def Ranked {α : Type} (Lt : α → α → Prop) (l : List α) (K : List α → Prop) (B : Prop) : Prop := (∀ r : List α, r.Perm l → r.Pairwise Lt → K r) ∧ ((¬∃ r : List α, r.Perm l ∧ r.Pairwise Lt) → B)
theorem ranked_iff {α β : Type} {Lt : α → α → Prop} {lt : α → α → Bool} (e : ∀ x y, Lt x y ↔ lt x y = true) (as : ∀ x y, lt x y = true → lt y x = false) {l : List α} {K : List α → Prop} {B} {y : β} {k : List α → β} {b : β} (h : ∀ r, K r ↔ y = k r) (g : B ↔ y = b) :
    Ranked Lt l K B ↔ y = ranked lt l k b := by
  have e' : Lt = fun x y => lt x y = true := by funext x y; exact propext (e x y)
  subst e'; unfold Ranked ranked; split
  · rename_i p; exact ⟨fun q => (h _).1 (q.1 _ sorts_perm p), fun q => ⟨fun r a c => (by rw [← sorts_unique as a c]; exact (h _).2 q), fun n => absurd ⟨_, sorts_perm, p⟩ n⟩⟩
  · rename_i p; exact ⟨fun q => g.1 (q.2 fun ⟨r, a, c⟩ => p (by rw [sorts_unique as a c]; exact c)), fun q => ⟨fun r a c => absurd (by rw [sorts_unique as a c]; exact c) p, fun _ => g.2 q⟩⟩

/-! ### The objects that were made before a fork (:292-302) -/
/-- The first number of the key (index, ident, func) of an item (key, obj) -/
def indexOf : V → Option Int | .cons (.cons i (.cons _ (.cons _ .nil))) (.cons _ .nil) => numOf i | _ => none
def earlier (a b : V) : Bool := match indexOf a, indexOf b with | some i, some j => decide (i < j) | _, _ => false
def Earlier (a b : V) : Prop := ∃ i j, indexOf a = some i ∧ indexOf b = some j ∧ i < j
theorem earlier_iff (a b : V) : Earlier a b ↔ earlier a b = true := by unfold Earlier earlier; cases indexOf a <;> cases indexOf b <;> simp
theorem earlier_as (a b : V) (h : earlier a b = true) : earlier b a = false := by
  unfold earlier at *; cases p : indexOf a <;> cases q : indexOf b <;> simp only [p, q] at h ⊢ <;> simp at h ⊢; omega
/-- One item: an Exception of func is told, and the next one follows. -/
def funcOf : V → Option V | .cons _ (.cons _ (.cons f .nil)) => some f | _ => none
theorem funcOf_iff {k f : V} : funcOf k = some f ↔ ∃ i d, k = V.list [i, d, f] := by
  constructor
  · intro h; unfold funcOf at h; split at h
    · cases h; exact ⟨_, _, rfl⟩
    · cases h
  · rintro ⟨i, d, rfl⟩; rfl
def afterOne (p : V) : M Unit := do
  let (k, o) ← unpackTwo p
  match funcOf k with
  | some f => do match ← tryE (callV f [o]) ["Exception"] with | .inl e => do let _ ← call "info" [st "after forker raised exception %s", excObj e]; return () | .inr _ => return ()
  | none => raise badShape
def AfterOne {β : Type} (w : World) (y : R β) (p : V) (s : S) (K : S → Prop) : Prop := UnpackTwo p w s y fun k o s =>
  (∀ i d f, k = V.list [i, d, f] → Attempt (fun r => Called f [o] [] w s r fun v s => r = (.ok v, s)) ["Exception"] y (fun e s => On (w.ask "info" [.str (cs "after forker raised exception %s"), excObj e] s) y fun _ s => K s) fun _ s => K s) ∧
  ((∀ i d f, k ≠ V.list [i, d, f]) → y = (.error badShape, s))
theorem called_last {f a k w s} {y : R V} : (Called f a k w s y fun v s => y = (.ok v, s)) ↔ y = callV f a k w s := (called_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
theorem afterOne_iff {β : Type} {w} {y : R β} (p s) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : AfterOne w y p s K ↔ y = Then (afterOne p w s) k := by
  unfold AfterOne afterOne; rw [bind_run, then_then]; refine unpackTwo_iff fun q o s => ?_
  dsimp only; cases c : funcOf q with
  | some f =>
    obtain ⟨i, d, e⟩ := funcOf_iff.1 c
    refine Iff.trans ⟨fun l => l.1 i d f e, fun l => ⟨fun _ _ _ e' => (by rw [e] at e'; cases e'; exact l), fun n => absurd e (n i d f)⟩⟩ ?_
    dsimp only; rw [bind_run, tryE_run, then_else]
    exact attempt_iff (fun _ => called_last) (fun _ _ => by simp only [bind_run, then_then]; exact on_iff fun _ _ => h _) fun _ _ => h _
  | none => exact ⟨fun l => l.2 fun i d f e => (by rw [funcOf_iff.2 ⟨i, d, e⟩] at c; cases c), fun l => ⟨fun i d f e => (by rw [funcOf_iff.2 ⟨i, d, e⟩] at c; cases c), fun _ => l⟩⟩
def runAfter (_ : Unit) : M V := do
  let l ← iterM (← meth (← gM "_afterfork_registry") "items")
  fun w s => ranked earlier l (fun r => (do Ut.eachM afterOne r; return V.none : M V) w s) (.error badShape, s)
def RunAfterAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := GAt "_afterfork_registry" s y fun g => Meth g "items" [] w s y fun v s => Iter v w s y fun l s =>
  Ranked Earlier l (fun r => Ut.Each (AfterOne w y) r s fun s => y = (.ok .none, s)) (y = (.error badShape, s))
theorem runAfter_iff {a w s y} : RunAfterAt a w s y ↔ y = runAfter a w s := by
  unfold RunAfterAt runAfter; simp only [bind_run]
  exact g_iff fun _ => meth_iff fun _ _ => iter_iff fun _ _ => ranked_iff earlier_iff earlier_as (fun _ => Ut.each_iff (fun v s K k h => afterOne_iff v s K k h) fun _ => Iff.rfl) Iff.rfl
/-- a is obj and func. -/
def registerAfter (a : V × V) : M V := do
  let g ← gM "_afterfork_registry"; let n ← call "next" [← gM "_afterfork_counter"]; let i ← call "id" [a.1]; let _ ← itemSet g (V.list [n, i, a.2]) a.1; return .none
def RegisterAfterAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := GAt "_afterfork_registry" s y fun g => GAt "_afterfork_counter" s y fun c => On (w.ask "next" [c] s) y fun n s => On (w.ask "id" [a.1] s) y fun i s =>
  ItemSet g (V.list [n, i, a.2]) a.1 w s y fun s => y = (.ok .none, s)
theorem registerAfter_iff {a w s y} : RegisterAfterAt a w s y ↔ y = registerAfter a w s := by unfold RegisterAfterAt registerAfter; mu

/-! ### Finalize (:316-395) -/
/-- `str(type(v))` -/
def typeStr (v : V) : M T := if isObj v = true then do strM (← call "type" [v]) else return cs "<class '" ++ (kindName v ++ cs "'>")
structure FinArgs where
  callback : V
  args : Option V := none
  kwargs : Option V := none
  exitpriority : Option V := none
/-- The TypeError for an exit priority that is no int: `"...{0!r}...{1!s}".format(p, type(p))` -/
def badPrio (p : V) : M V := if isObj p = true then do let t ← call "type" [p]; let r ← repA p; let u ← strM t; raise (typeX (cs "Exitpriority (" ++ (r ++ (cs ") must be None or int, not " ++ u))))
  else do let r ← repA p; raise (typeX (cs "Exitpriority (" ++ (r ++ (cs ") must be None or int, not <class '" ++ (kindName p ++ cs "'>")))))
def BadPrio (p : V) (w : World) (s : S) (y : R V) : Prop := (isObj p = true → On (w.ask "type" [p] s) y fun t s => RepW w y .whole p s fun r s => Str t w s y fun u s => y = (.error (builtinX "TypeError" [] (cs "Exitpriority (" ++ (r ++ (cs ") must be None or int, not " ++ u)))), s)) ∧
  (¬isObj p = true → RepW w y .whole p s fun r s => y = (.error (builtinX "TypeError" [] (cs "Exitpriority (" ++ (r ++ (cs ") must be None or int, not <class '" ++ (kindName p ++ cs "'>"))))), s))
theorem badPrio_iff {p w s y} : BadPrio p w s y ↔ y = badPrio p w s := by unfold BadPrio badPrio; mu <;> exact Iff.rfl
/-- What follows the two checks -/
def finRest (o : V) (a : FinArgs) : M V := do
  let _ ← setV o "_callback" a.callback; let _ ← setV o "_args" (dflt a.args (V.list []))
  let k ← (do if (← truthM (dflt a.kwargs .none)) = true then return dflt a.kwargs .none else newM 0 (.dict .nil) : M V)
  let _ ← setV o "_kwargs" k
  let n ← call "next" [← gM "_finalizer_counter"]; let _ ← setV o "_key" (V.list [dflt a.exitpriority .none, n])
  let p ← call "os.getpid"; let _ ← setV o "_pid" p
  let g ← gM "_finalizer_registry"; let k ← readP o "_key"; let _ ← itemSet g k o; return .none
def FinRest (o cb args kw prio : V) (w : World) (s : S) (y : R V) : Prop := Put o "_callback" cb w s y fun s => Put o "_args" args w s y fun s => Truth kw w s y fun b s =>
  let Go : V → S → Prop := fun k s => Put o "_kwargs" k w s y fun s => GAt "_finalizer_counter" s y fun c => On (w.ask "next" [c] s) y fun n s => Put o "_key" (V.list [prio, n]) w s y fun s => On (w.ask "os.getpid" [] s) y fun p s => Put o "_pid" p w s y fun s =>
    GAt "_finalizer_registry" s y fun g => ReadP o "_key" w s y fun k s => ItemSet g k o w s y fun s => y = (.ok .none, s)
  (b = true → Go kw s) ∧ (¬b = true → Go (newV s 0 (.dict .nil)) s)
theorem finRest_iff {o a w s y} : FinRest o a.callback (dflt a.args (V.list [])) (dflt a.kwargs .none) (dflt a.exitpriority .none) w s y ↔ y = finRest o a w s := by unfold FinRest finRest; mu
/-- a is self, obj and the other arguments. -/
def finInit (a : V × V × FinArgs) : M V := do
  let p := dflt a.2.2.exitpriority .none
  if p ≠ .none ∧ numOf p = none then badPrio p
  else if a.2.1 = .none then (if p = .none then raise (builtinX "ValueError" [] (cs "Without object, exitpriority cannot be None")) else finRest a.1 a.2.2)
  else do let r ← call "weakref.ref" [a.2.1, a.1]; let _ ← setV a.1 "_weakref" r; finRest a.1 a.2.2
def FinInitAt (a : V × V × FinArgs) (w : World) (s : S) (y : R V) : Prop := ∀ args, Arg a.2.2.args (V.list []) args → ∀ kw, Arg a.2.2.kwargs .none kw → ∀ p, Arg a.2.2.exitpriority .none p →
  (p ≠ .none ∧ numOf p = none → BadPrio p w s y) ∧ (¬(p ≠ .none ∧ numOf p = none) → (a.2.1 = .none → (p = .none → y = (.error (builtinX "ValueError" [] (cs "Without object, exitpriority cannot be None")), s)) ∧ (¬p = .none → FinRest a.1 a.2.2.callback args kw p w s y)) ∧
    (¬a.2.1 = .none → On (w.ask "weakref.ref" [a.2.1, a.1] s) y fun r s => Put a.1 "_weakref" r w s y fun s => FinRest a.1 a.2.2.callback args kw p w s y))
theorem finInit_iff {a w s y} : FinInitAt a w s y ↔ y = finInit a w s := by
  unfold FinInitAt finInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]
  simp only [ite_run, bind_run]
  exact if_iff badPrio_iff (if_iff (if_iff Iff.rfl finRest_iff) (on_iff fun _ _ => put_iff fun _ _ => finRest_iff))

/-- `del d[self._key]` -/
def delKey (d o : V) : M Unit := do let k ← readP o "_key"; if plain d = true then raise (noDelX d) else do let _ ← call "del []" [d, k]; return ()
def DelKey (d o : V) (w : World) (s : S) (r : R Unit) : Prop := ReadP o "_key" w s r fun k s => (plain d = true → r = (.error (noDelX d), s)) ∧ (¬plain d = true → On (w.ask "del []" [d, k] s) r fun _ s => r = (.ok (), s))
theorem delKey_iff {d o w s r} : DelKey d o w s r ↔ r = delKey d o w s := by unfold DelKey delKey; mu
/-- `self._weakref = self._callback = self._args = self._kwargs = self._key = None`, from the left -/
def clear5 (o : V) : M Unit := do let _ ← setV o "_weakref" .none; let _ ← setV o "_callback" .none; let _ ← setV o "_args" .none; let _ ← setV o "_kwargs" .none; let _ ← setV o "_key" .none; return ()
def Clear5 {β : Type} (o : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Put o "_weakref" .none w s y fun s => Put o "_callback" .none w s y fun s => Put o "_args" .none w s y fun s => Put o "_kwargs" .none w s y fun s => Put o "_key" .none w s y fun s => K s
theorem clear5_iff {β : Type} {o w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : Clear5 o w s y K ↔ y = Then (clear5 o w s) k := by
  unfold Clear5 clear5; simp only [bind_run, then_then, pure_run, then_ok]; exact put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => h _
/-- The pairs of a dict -/
def pairsIn (k : V) : Option (List (V × V)) := if kindName k = cs "dict" then (match inner k with | V.dict l => l.members | l => l.members).bind fun l => l.mapM fun p => match p with | V.cons a (.cons b .nil) => some (a, b) | _ => none else none
/-- The keys of `**k`: none when one of them is no text -/
def textKeys (l : List (V × V)) : Option Names := l.mapM fun p => match p.1 with | .str t => some (t, p.2) | _ => none
/-- `self._callback(*self._args, **self._kwargs)`: the names are read first, then `**`, then `*` is gone through. -/
def runBack (o : V) : M V := do
  let f ← readP o "_callback"; let a ← readP o "_args"; let k ← readP o "_kwargs"
  match pairsIn k with
  | none => if isObj k = true then raise badShape else raise (typeX (cs "Value after ** must be a mapping, not " ++ kindName k))
  | some l => do
    let a ← (if isObj a = false ∧ itemsU a = none ∧ rawIn a = none then raise (typeX (cs "Value after * must be an iterable, not " ++ kindName a)) else iterZ a : M (List V))
    if plain f = true then raise (notCallable f) else match textKeys l with | none => raise (typeX (cs "keywords must be strings")) | some n => callV f a n
def RunBack {β : Type} (o : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ReadP o "_callback" w s y fun f s => ReadP o "_args" w s y fun a s => ReadP o "_kwargs" w s y fun k s =>
  (pairsIn k = none → (isObj k = true → y = (.error badShape, s)) ∧ (¬isObj k = true → y = (.error (typeX (cs "Value after ** must be a mapping, not " ++ kindName k)), s))) ∧
  ∀ l, pairsIn k = some l → (isObj a = false ∧ itemsU a = none ∧ rawIn a = none → y = (.error (typeX (cs "Value after * must be an iterable, not " ++ kindName a)), s)) ∧ (¬(isObj a = false ∧ itemsU a = none ∧ rawIn a = none) → IterZ a w s y fun a s =>
    (plain f = true → y = (.error (notCallable f), s)) ∧ (¬plain f = true → (∀ n : Names, l = n.map (fun x => (.str x.1, x.2)) → Called f a n w s y K) ∧ ((¬∃ n : Names, l = n.map (fun x => (.str x.1, x.2))) → y = (.error (typeX (cs "keywords must be strings")), s))))
theorem textKeys_iff : ∀ {l : List (V × V)} {n : Names}, textKeys l = some n ↔ l = n.map fun x => (.str x.1, x.2)
  | [], n => by cases n <;> simp [textKeys]
  | (k, v) :: l, n => by
    have ih := fun n => @textKeys_iff l n
    unfold textKeys at ih ⊢; rw [List.mapM_cons]
    cases k with
    | str t => cases n with
      | nil => simp [Option.bind_eq_some_iff]
      | cons a n =>
        obtain ⟨x, z⟩ := a
        simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, ih, List.map_cons, List.cons.injEq, Prod.mk.injEq, V.str.injEq, Option.pure_def, Option.some.injEq]
        exact ⟨fun ⟨q, e, g⟩ => ⟨g.1, by rw [← g.2]; exact e⟩, fun ⟨g, e⟩ => ⟨n, e, g, rfl⟩⟩
    | _ => cases n <;> simp
theorem runBack_iff {β : Type} {o w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : RunBack o w s y K ↔ y = Then (runBack o w s) k := by
  unfold RunBack runBack; simp only [bind_run, then_then]
  refine readP_iff fun f _ => readP_iff fun a _ => readP_iff fun q s => ?_
  cases e : pairsIn q with
  | none => dsimp only; rw [ite_run, then_ite]; exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ r => by cases r⟩⟩ (if_iff Iff.rfl Iff.rfl)
  | some l =>
    refine Iff.trans ⟨fun g => g.2 l rfl, fun g => ⟨fun r => (by cases r), fun _ r => by cases r; exact g⟩⟩ ?_
    dsimp only; simp only [bind_run, ite_run, then_then, then_ite]
    refine if_iff Iff.rfl (iterZ_iff fun a s => if_iff Iff.rfl ?_)
    cases t : textKeys l with
    | none => have n : ¬∃ n : Names, l = n.map fun x => (.str x.1, x.2) := fun ⟨n, r⟩ => (by rw [textKeys_iff.2 r] at t; cases t); exact ⟨fun g => g.2 n, fun g => ⟨fun m r => absurd ⟨m, r⟩ n, fun _ => g⟩⟩
    | some n => have r := textKeys_iff.1 t; exact Iff.trans ⟨fun g => g.1 n r, fun g => ⟨fun m r' => (by have := textKeys_iff.2 r'; rw [t] at this; cases this; exact g), fun q => absurd ⟨n, r⟩ q⟩⟩ (called_iff h)
/-- self and the four arguments with defaults; the first one, wr, is not looked at. -/
structure CallArgs where
  self : V
  wr : Option V := none
  registry : Option V := none
  subDebug : Option V := none
  getpid : Option V := none
def finCall (a : CallArgs) : M V := do
  let d := dflt a.subDebug (cls "sub_debug")
  match ← tryE (delKey (dflt a.registry (cls "_finalizer_registry")) a.self) ["KeyError"] with
  | .inl _ => do let _ ← callV d [st "finalizer no longer registered"]; return .none
  | .inr _ => do
    let p ← readP a.self "_pid"; let q ← callV (dflt a.getpid (cls "os.getpid"))
    if (← truthM (← Ut.neM p q)) = true then do let _ ← callV d [st "finalizer ignored because different process"]; clear5 a.self; return .none
    else do
      let f ← readP a.self "_callback"; let x ← readP a.self "_args"; let k ← readP a.self "_kwargs"
      let _ ← callV d [st "finalizer calling %s with args %s and kwargs %s", f, x, k]
      let r ← runBack a.self; clear5 a.self; return r
def FinCallAt (a : CallArgs) (w : World) (s : S) (y : R V) : Prop := ∀ g, Arg a.registry (.meth (cs "_finalizer_registry")) g → ∀ d, Arg a.subDebug (.meth (cs "sub_debug")) d → ∀ h, Arg a.getpid (.meth (cs "os.getpid")) h →
  Attempt (DelKey g a.self w s) ["KeyError"] y (fun _ s => Called d [.str (cs "finalizer no longer registered")] [] w s y fun _ s => y = (.ok .none, s)) fun _ s =>
    ReadP a.self "_pid" w s y fun p s => Called h [] [] w s y fun q s => NotSame p q w s y fun e s => Truth e w s y fun b s =>
      (b = true → Called d [.str (cs "finalizer ignored because different process")] [] w s y fun _ s => Clear5 a.self w s y fun s => y = (.ok .none, s)) ∧
      (¬b = true → ReadP a.self "_callback" w s y fun f s => ReadP a.self "_args" w s y fun x s => ReadP a.self "_kwargs" w s y fun k s => Called d [.str (cs "finalizer calling %s with args %s and kwargs %s"), f, x, k] [] w s y fun _ s =>
        RunBack a.self w s y fun r s => Clear5 a.self w s y fun s => y = (.ok r, s))
theorem finCall_iff {a w s y} : FinCallAt a w s y ↔ y = finCall a w s := by
  unfold FinCallAt finCall; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]
  simp only [bind_run, tryE_run]
  refine attempt_iff (fun _ => delKey_iff) (fun _ _ => by mu) fun _ _ => ?_
  simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => called_iff fun _ _ => notSame_iff fun _ _ => truth_iff fun _ _ => if_iff (called_iff fun _ _ => clear5_iff fun _ => Iff.rfl)
    (readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => runBack_iff fun _ _ => clear5_iff fun _ => Iff.rfl)
def cancelM (o : V) : M V := do
  let g ← gM "_finalizer_registry"
  match ← tryE (delKey g o) ["KeyError"] with | .inl _ => return .none | .inr _ => do clear5 o; return .none
def CancelAt (o : V) (w : World) (s : S) (y : R V) : Prop := GAt "_finalizer_registry" s y fun g => Attempt (DelKey g o w s) ["KeyError"] y (fun _ s => y = (.ok .none, s)) fun _ s => Clear5 o w s y fun s => y = (.ok .none, s)
theorem cancel_iff {a w s y} : CancelAt a w s y ↔ y = cancelM a w s := by
  unfold CancelAt cancelM; simp only [bind_run, tryE_run]
  exact g_iff fun _ => attempt_iff (fun _ => delKey_iff) (fun _ _ => Iff.rfl) fun _ _ => clear5_iff fun _ => Iff.rfl
def stillActive (o : V) : M V := do let k ← readP o "_key"; return .bool (← inM k (← gM "_finalizer_registry"))
def StillActiveAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_key" w s y fun k s => GAt "_finalizer_registry" s y fun g => InAt k g w s y fun b s => y = (.ok (.bool b), s)
theorem stillActive_iff {a w s y} : StillActiveAt a w s y ↔ y = stillActive a w s := by unfold StillActiveAt stillActive; mu
/-- `if self.<n>: x += <t> + str(self.<n>)` -/
def partOf (o : V) (n t : String) (x : T) : M T := do if (← truthM (← readP o n)) = true then do let r ← strA (← readP o n); return x ++ (cs t ++ r) else return x
def PartOf {β : Type} (o : V) (n t : String) (x : T) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := ReadP o n w s y fun v s => Truth v w s y fun b s => (b = true → ReadP o n w s y fun v s => StrA v w s y fun r s => K (x ++ (cs t ++ r)) s) ∧ (¬b = true → K x s)
theorem partOf_iff {β : Type} {o n t x w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PartOf o n t x w s y K ↔ y = Then (partOf o n t x w s) k := by
  unfold PartOf partOf; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => strA_iff fun _ _ => h _ _) (h _ _)
/-- The text for v, which self._weakref() gave; it is None when that could not be asked. The compiler makes `'<%s ...%s' % (a, b)` a joined text: a is written before b is computed. -/
def finShown (o v : V) : M V := do
  if v = .none then do let n ← strA (← readP (← readP o "__class__") "__name__"); return .str (cs "<" ++ (n ++ cs " object, dead>"))
  else do
    let n ← strA (← readP (← readP o "__class__") "__name__"); let f ← readP o "_callback"; let g ← readP o "_callback"; let c ← strA (← getOr f "__name__" g)
    let x ← partOf o "_args" ", args=" (cs "<" ++ (n ++ (cs " object, callback=" ++ c))); let x ← partOf o "_kwargs" ", kwargs=" x
    let p ← itemAt (← readP o "_key") 0
    if p = .none then return .str (x ++ cs ">") else do let r ← strA (← itemAt (← readP o "_key") 0); return .str (x ++ (cs ", exitpriority=" ++ (r ++ cs ">")))
def FinShown (o : V) (w : World) (y : R V) (v : V) (s : S) : Prop := (v = .none → ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => StrA n w s y fun n s => y = (.ok (.str (cs "<" ++ (n ++ cs " object, dead>"))), s)) ∧ (¬v = .none →
    ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => StrA n w s y fun n s => ReadP o "_callback" w s y fun f s => ReadP o "_callback" w s y fun g s => GetOr f "__name__" g w s y fun c s => StrA c w s y fun c s =>
      PartOf o "_args" ", args=" (cs "<" ++ (n ++ (cs " object, callback=" ++ c))) w s y fun x s => PartOf o "_kwargs" ", kwargs=" x w s y fun x s => ReadP o "_key" w s y fun k s => ItemAt k 0 w s y fun p s =>
        (p = .none → y = (.ok (.str (x ++ cs ">")), s)) ∧ (¬p = .none → ReadP o "_key" w s y fun k s => ItemAt k 0 w s y fun p s => StrA p w s y fun r s => y = (.ok (.str (x ++ (cs ", exitpriority=" ++ (r ++ cs ">")))), s)))
theorem finShown_iff {o w y v s} : FinShown o w y v s ↔ y = finShown o v w s := by
  unfold FinShown finShown; simp only [ite_run, bind_run]
  exact if_iff (readP_iff fun _ _ => readP_iff fun _ _ => strA_iff fun _ _ => Iff.rfl) (readP_iff fun _ _ => readP_iff fun _ _ => strA_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => getOr_iff fun _ _ => strA_iff fun _ _ => partOf_iff fun _ _ => partOf_iff fun _ _ =>
    readP_iff fun _ _ => itemAt_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => itemAt_iff fun _ _ => strA_iff fun _ _ => Iff.rfl))
def finRepr (o : V) : M V := do match ← tryE (meth o "_weakref") ["AttributeError", "TypeError"] with | .inl _ => finShown o .none | .inr v => finShown o v
def FinReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := Attempt (fun r => Meth o "_weakref" [] w s r fun v s => r = (.ok v, s)) ["AttributeError", "TypeError"] y (fun _ s => FinShown o w y .none s) fun v s => FinShown o w y v s
theorem finRepr_iff {o w s y} : FinReprAt o w s y ↔ y = finRepr o w s := by
  unfold FinReprAt finRepr; rw [bind_run, tryE_run]; exact attempt_iff (fun _ => meth_last) (fun _ _ => finShown_iff) fun _ _ => finShown_iff

/-! ### _run_finalizers (:398-436) -/
/-- `p >= m` for the priority p of a key and an m that is not None -/
def geM (p m : V) : M V := match numOf p with
  | none => raise badShape
  | some _ => if isObj m = true then call ">=" [p, m] else match leV m p with | some b => return .bool b | none => raise (typeX (cs "'>=' not supported between instances of '" ++ (kindName p ++ (cs "' and '" ++ (kindName m ++ cs "'")))))
def GeM {β : Type} (p m : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (numOf p = none → y = (.error badShape, s)) ∧ (¬numOf p = none → (isObj m = true → On (w.ask ">=" [p, m] s) y K) ∧ (¬isObj m = true →
  (∀ b, LeIs m p b → K (.bool b) s) ∧ ((¬∃ b, LeIs m p b) → y = (.error (typeX (cs "'>=' not supported between instances of '" ++ (kindName p ++ (cs "' and '" ++ (kindName m ++ cs "'"))))), s))))
theorem geM_iff {β : Type} {p m w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GeM p m w s y K ↔ y = Then (geM p m w s) k := by
  unfold GeM geM; cases numOf p with
  | none => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun n => absurd rfl n⟩⟩
  | some i =>
    refine Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun q => (by cases q), fun _ => g⟩⟩ ?_
    dsimp only; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
    simp only [leIs_iff]; cases leV m p with
    | none => exact ⟨fun g => g.2 (by simp), fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩
    | some b => exact ⟨fun g => (h _ _).1 (g.1 b rfl), fun g => ⟨fun _ q => (by cases q; exact (h _ _).2 g), fun n => absurd ⟨b, rfl⟩ n⟩⟩
/-- What the inner function f of _run_finalizers says of a key: `p[0] is not None` without a least priority, else `p[0] is not None and p[0] >= minpriority` -/
def pickM (m key : V) : M V := do
  let p ← itemAt key 0
  if p = .none then return .bool false else if m = .none then return .bool true else do geM (← itemAt key 0) m
def Pick {β : Type} (m key : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ItemAt key 0 w s y fun p s => (p = .none → K (.bool false) s) ∧ (¬p = .none → (m = .none → K (.bool true) s) ∧ (¬m = .none → ItemAt key 0 w s y fun p s => GeM p m w s y K))
theorem pick_iff {β : Type} {m q w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Pick m q w s y K ↔ y = Then (pickM m q w s) k := by
  unfold Pick pickM; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact itemAt_iff fun _ _ => if_iff (h _ _) (if_iff (h _ _) (itemAt_iff fun _ _ => geM_iff h))
def PickAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Pick a.1 a.2 w s y fun v s => y = (.ok v, s)
def pickA (a : V × V) : M V := pickM a.1 a.2
theorem pickAt_iff {a w s y} : PickAt a w s y ↔ y = pickA a w s := (pick_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure]; rfl)
/-- The two numbers of a key, (exit priority, number of the finalizer) -/
def prioOf : V → Option (Int × Int) | .cons p (.cons n .nil) => (numOf p).bind fun p => (numOf n).map fun n => (p, n) | _ => none
def sooner (a b : V) : Bool := match prioOf a, prioOf b with | some p, some q => decide (q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)) | _, _ => false
/-- a comes before b: its priority is higher, or it is the same and a was made later. -/
def Sooner (a b : V) : Prop := ∃ p q, prioOf a = some p ∧ prioOf b = some q ∧ (q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2))
theorem sooner_iff (a b : V) : Sooner a b ↔ sooner a b = true := by unfold Sooner sooner; cases prioOf a <;> cases prioOf b <;> simp
theorem sooner_as (a b : V) (h : sooner a b = true) : sooner b a = false := by
  unfold sooner at *; cases p : prioOf a <;> cases q : prioOf b <;> simp only [p, q] at h ⊢ <;> simp at h ⊢; omega
/-- One key: a finalizer that is still there is called, and an Exception of it is printed. -/
def finOne (key : V) : M Unit := do
  let f ← meth (← gM "_finalizer_registry") "get" [key]
  if f = .none then return () else do
    let _ ← call "sub_debug" [st "calling %s", f]
    match ← tryE (callV f) ["Exception"] with | .inl e => do let _ ← call "import" [st "traceback"]; let _ ← call "traceback.print_exc" [] (handling e); return () | .inr _ => return ()
def FinOne {β : Type} (w : World) (y : R β) (key : V) (s : S) (K : S → Prop) : Prop := GAt "_finalizer_registry" s y fun g => Meth g "get" [key] w s y fun f s => (f = .none → K s) ∧ (¬f = .none → On (w.ask "sub_debug" [.str (cs "calling %s"), f] s) y fun _ s =>
  Attempt (fun r => Called f [] [] w s r fun v s => r = (.ok v, s)) ["Exception"] y (fun e s => On (w.ask "import" [.str (cs "traceback")] s) y fun _ s => On (w.ask "traceback.print_exc" [] s [(cs "sys.exception()", excObj e)]) y fun _ s => K s) fun _ s => K s)
theorem finOne_iff {β : Type} {w} {y : R β} (q s) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : FinOne w y q s K ↔ y = Then (finOne q w s) k := by
  unfold FinOne finOne; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, tryE_run, then_else]
  exact g_iff fun _ => meth_iff fun _ _ => if_iff (h _) (on_iff fun _ _ => attempt_iff (fun _ => called_last) (fun _ _ => on_iff fun _ _ => on_iff fun _ _ => h _) fun _ _ => h _)
/-- One key and whether f says yes -/
def asked (m key : V) : M (V × Bool) := do let b ← truthM (← pickM m key); return (key, b)
def Asked {β : Type} (m : V) (w : World) (y : R β) (key : V) (s : S) (K : V × Bool → S → Prop) : Prop := Pick m key w s y fun v s => Truth v w s y fun b s => K (key, b) s
theorem asked_iff {β : Type} {m w} {y : R β} (q s) (K : V × Bool → S → Prop) (k : V × Bool → S → R β) (h : ∀ v s, K v s ↔ y = k v s) : Asked m w y q s K ↔ y = Then (asked m q w s) k := by
  unfold Asked asked; simp only [bind_run, then_then, pure_run, then_ok]; exact pick_iff fun _ _ => truth_iff fun _ _ => h _ _
def yeses (l : List (V × Bool)) : List V := (l.filter (·.2)).map (·.1)
def runFinalizers (a : Option V) : M V := do
  let m := dflt a .none
  if (← gM "_finalizer_registry") = .none then return .none else do
    let l ← iterM (← gM "_finalizer_registry"); let l ← Tm.eachM (asked m) l
    fun w s => ranked sooner (yeses l) (fun r => (do Ut.eachM finOne r; if m = .none then do let _ ← meth (← gM "_finalizer_registry") "clear"; return .none else return V.none : M V) w s) (.error badShape, s)
def RunFinalizersAt (a : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a .none m → GAt "_finalizer_registry" s y fun g => (g = .none → y = (.ok .none, s)) ∧ (¬g = .none → GAt "_finalizer_registry" s y fun g => Iter g w s y fun l s =>
  Tm.EachAt (Asked m w y) l s fun l s => Ranked Sooner ((l.filter (·.2)).map (·.1)) (fun r => Ut.Each (FinOne w y) r s fun s =>
    (m = .none → GAt "_finalizer_registry" s y fun g => Meth g "clear" [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬m = .none → y = (.ok .none, s))) (y = (.error badShape, s)))
theorem runFinalizers_iff {a w s y} : RunFinalizersAt a w s y ↔ y = runFinalizers a w s := by
  unfold RunFinalizersAt runFinalizers; rw [arg_all]; simp only [bind_run, ite_run]
  exact g_iff fun _ => if_iff Iff.rfl (g_iff fun _ => iter_iff fun _ _ => Tm.each_iff (F := Asked _ w y) (f := asked _) (fun v s K k h => asked_iff v s K k h) fun _ _ => ranked_iff sooner_iff sooner_as (fun _ => Ut.each_iff (fun v s K k h => finOne_iff v s K k h) fun _ => by mu) Iff.rfl)

/-! ### is_exiting and _exit_function (:442-490) -/
def isExiting (_ : Unit) : M V := do let v ← gM "_exiting"; if (← truthM v) = true then return v else do return .bool (decide ((← gM "_exiting") = .none))
def IsExitingAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := GAt "_exiting" s y fun v => Truth v w s y fun b s => (b = true → y = (.ok v, s)) ∧ (¬b = true → GAt "_exiting" s y fun v => ∀ r, (r = true ↔ v = .none) → y = (.ok (.bool r), s))
theorem isExiting_iff {a w s y} : IsExitingAt a w s y ↔ y = isExiting a w s := by
  unfold IsExitingAt isExiting; simp only [bind_run, ite_run]
  exact g_iff fun _ => truth_iff fun _ _ => if_iff Iff.rfl (g_iff fun v => (one_iff (c := decide (v = V.none)) fun r => by cases r <;> simp).trans Iff.rfl)
structure ExitArgs where
  info : Option V := none
  debug : Option V := none
  run : Option V := none
  children : Option V := none
  current : Option V := none
/-- A daemon is told of and ended; joinOne waits for a process. -/
def termOne (i p : V) : M Unit := do if (← truthM (← readP p "daemon")) = true then do let _ ← callV i [st "calling terminate() for daemon %s", ← readP p "name"]; let _ ← meth (← readP p "_popen") "terminate"; return () else return ()
def joinOne (i p : V) : M Unit := do let _ ← callV i [st "calling join() for process %s", ← readP p "name"]; let _ ← meth p "join"; return ()
def TermOne {β : Type} (i : V) (w : World) (y : R β) (p : V) (s : S) (K : S → Prop) : Prop := ReadP p "daemon" w s y fun d s => Truth d w s y fun b s => (b = true → ReadP p "name" w s y fun n s => Called i [.str (cs "calling terminate() for daemon %s"), n] [] w s y fun _ s =>
  ReadP p "_popen" w s y fun o s => Meth o "terminate" [] w s y fun _ s => K s) ∧ (¬b = true → K s)
def JoinOne {β : Type} (i : V) (w : World) (y : R β) (p : V) (s : S) (K : S → Prop) : Prop := ReadP p "name" w s y fun n s => Called i [.str (cs "calling join() for process %s"), n] [] w s y fun _ s => Meth p "join" [] w s y fun _ s => K s
theorem termOne_iff {β : Type} {i w} {y : R β} (p s) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : TermOne i w y p s K ↔ y = Then (termOne i p w s) k := by
  unfold TermOne termOne; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => called_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => h _) (h _)
theorem joinOne_iff {β : Type} {i w} {y : R β} (p s) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : JoinOne i w y p s K ↔ y = Then (joinOne i p w s) k := by
  unfold JoinOne joinOne; simp only [bind_run, then_then, pure_run, then_ok]; exact readP_iff fun _ _ => called_iff fun _ _ => meth_iff fun _ _ => h _
def exitFunction (a : ExitArgs) : M V := do
  let i := dflt a.info (cls "info"); let d := dflt a.debug (cls "debug"); let r := dflt a.run (cls "_run_finalizers"); let l := dflt a.children (cls "active_children")
  if (← truthM (← gM "_exiting")) = true then return .none else do
    setG "_exiting" (.bool true)
    let _ ← callV i [st "process shutting down"]; let _ ← callV d [st "running all \"atexit\" finalizers with priority >= 0"]; let _ ← callV r [.int 0]
    let c ← callV (dflt a.current (cls "current_process"))
    let _ ← (if c = .none then return () else do Ut.eachM (termOne i) (← iterZ (← callV l)); Ut.eachM (joinOne i) (← iterZ (← callV l)) : M Unit)
    let _ ← callV d [st "running the remaining \"atexit\" finalizers"]; let _ ← callV r; return .none
def ExitFunctionAt (a : ExitArgs) (w : World) (s : S) (y : R V) : Prop := ∀ i, Arg a.info (.meth (cs "info")) i → ∀ d, Arg a.debug (.meth (cs "debug")) d → ∀ r, Arg a.run (.meth (cs "_run_finalizers")) r → ∀ l, Arg a.children (.meth (cs "active_children")) l → ∀ c, Arg a.current (.meth (cs "current_process")) c →
  GAt "_exiting" s y fun v => Truth v w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → Called i [.str (cs "process shutting down")] [] w (nowG "_exiting" (.bool true) s) y fun _ s =>
    Called d [.str (cs "running all \"atexit\" finalizers with priority >= 0")] [] w s y fun _ s => Called r [.int 0] [] w s y fun _ s => Called c [] [] w s y fun c s =>
      let Rest : S → Prop := fun s => Called d [.str (cs "running the remaining \"atexit\" finalizers")] [] w s y fun _ s => Called r [] [] w s y fun _ s => y = (.ok .none, s)
      (c = .none → Rest s) ∧ (¬c = .none → Called l [] [] w s y fun v s => IterZ v w s y fun v s => Ut.Each (TermOne i w y) v s fun s => Called l [] [] w s y fun v s => IterZ v w s y fun v s => Ut.Each (JoinOne i w y) v s Rest))
theorem exitFunction_iff {a w s y} : ExitFunctionAt a w s y ↔ y = exitFunction a w s := by
  unfold ExitFunctionAt exitFunction; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]
  simp only [bind_run, ite_run, setG_run, then_ok, then_ite, then_then, pure_run]
  exact g_iff fun _ => truth_iff fun _ _ => if_iff Iff.rfl (called_iff fun _ _ => called_iff fun _ _ => called_iff fun _ _ => called_iff fun _ _ => if_iff (called_iff fun _ _ => called_iff fun _ _ => Iff.rfl)
    (called_iff fun _ _ => iterZ_iff fun _ _ => Ut.each_iff (fun v s K k h => termOne_iff v s K k h) fun _ => called_iff fun _ _ => iterZ_iff fun _ _ => Ut.each_iff (fun v s K k h => joinOne_iff v s K k h) fun _ => called_iff fun _ _ => called_iff fun _ _ => Iff.rfl))

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu
