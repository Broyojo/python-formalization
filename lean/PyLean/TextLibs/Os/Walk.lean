import PyLean.TextLibs.Os.Paths
import PyLean.TextLibs.Pyd.Lists

/-! Lib/os.py: walk (:315-453), with the law. The file system is the outside: scandir, its iterator, its entries, islink and join are asked each time, and may answer in another way the next time or raise. A list that the caller gets is known by its number (Pyd/Lists.lean), so that what the caller does to it is seen. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Steps that walk and fwalk share -/
/-- The result of a step that P describes goes on to K. -/
def Got {α β : Type} (P : R α → Prop) (y : R β) (K : α → S → Prop) : Prop := ∀ x, P x → On x y K
theorem got_iff {α β : Type} {P : R α → Prop} {r : R α} {y : R β} {K} {k : α → S → R β} (h0 : ∀ x, P x ↔ x = r) (h : ∀ a s, K a s ↔ y = k a s) : Got P y K ↔ y = Then r k :=
  ⟨fun l => (on_iff h).1 (l _ ((h0 _).2 rfl)), fun l x hx => by rw [(h0 x).1 hx]; exact (on_iff h).2 l⟩
def tupleV (l : List V) : V := V.list (.meth (cs "tuple") :: l)
/-- `[...]` with these members: a new list, whose number the outside says; no list has it yet. -/
def newList (l : List V) : M V := do
  match ← call "new list" with
  | .obj n => fun _ s => if s.attrs (slot n) = none then (.ok (.obj n), s.put [(slot n, V.list l)]) else (.error badShape, s)
  | _ => raise badShape
def NewList (l : List V) (w : World) (s : S) (x : R V) : Prop := On (w.ask "new list" [] s) x fun r s =>
  (∀ n, r = .obj n → (s.attrs (slot n) = none → x = (.ok (.obj n), s.put [(slot n, V.list l)])) ∧ (¬s.attrs (slot n) = none → x = (.error badShape, s))) ∧ ((∀ n, r ≠ .obj n) → x = (.error badShape, s))
theorem newList_iff {l w s x} : NewList l w s x ↔ x = newList l w s := by
  unfold newList; rw [bind_run]
  refine on_iff fun r s => ?_
  cases r with
  | obj n => exact ⟨fun q => (if_iff Iff.rfl Iff.rfl).1 (q.1 n rfl), fun q => ⟨fun _ e => (by cases e; exact (if_iff Iff.rfl Iff.rfl).2 q), fun e => absurd rfl (e n)⟩⟩
  | _ => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-- `v[:0]`: nothing, as a text, as a tuple, or as an object such as bytes -/
def noneOf (v : V) : M V := match v with | .str _ => return .str [] | .obj n => call "[:0]" [.obj n] | v => if (tupleOf v).isSome = true then return tupleV [] else raise badShape
def NoneOf (v : V) (w : World) (s : S) (x : R V) : Prop := (∀ t, v = .str t → x = (.ok (.str []), s)) ∧ (∀ n, v = .obj n → x = w.ask "[:0]" [v] s) ∧ ((∀ t, v ≠ .str t) → (∀ n, v ≠ .obj n) →
  ((tupleOf v).isSome = true → x = (.ok (tupleV []), s)) ∧ (¬(tupleOf v).isSome = true → x = (.error badShape, s)))
theorem noneOf_iff {v w s x} : NoneOf v w s x ↔ x = noneOf v w s := by
  unfold NoneOf
  cases v with
  | str t => exact ⟨fun q => q.1 t rfl, fun q => ⟨fun _ _ => q, fun _ e => (by cases e), fun e => absurd rfl (e t)⟩⟩
  | obj n => exact ⟨fun q => q.2.1 n rfl, fun q => ⟨fun _ e => (by cases e), fun _ _ => q, fun _ e => absurd rfl (e n)⟩⟩
  | _ =>
    refine Iff.trans ⟨fun q => q.2.2 (fun _ e => (by cases e)) fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ => q⟩⟩ ?_
    unfold noneOf; dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- The name of the type of a value that is no object; a float has its name in front (Ut/Nums.lean, fltV). -/
def kindOf (v : V) : T := match v with | .cons (.meth n) _ => n | .dict (.cons (.meth n) _) => n | v => typeName v
def noConcat (b : V) : X := typeX (cs "can only concatenate str (not \"" ++ (kindOf b ++ cs "\") to str"))
/-- `a + b`, for a text or an object a: an object on one side is asked. -/
def plus (a b : V) : M V := if isObj a = true ∨ isObj b = true then call "+" [a, b] else match a with
  | .str x => match b with | .str y => return .str (x ++ y) | b => raise (noConcat b)
  | _ => raise badShape
def Plus (a b : V) (w : World) (s : S) (x : R V) : Prop := (isObj a = true ∨ isObj b = true → x = w.ask "+" [a, b] s) ∧ (¬(isObj a = true ∨ isObj b = true) →
  (∀ t, a = .str t → (∀ u, b = .str u → x = (.ok (.str (t ++ u)), s)) ∧ ((∀ u, b ≠ .str u) → x = (.error (noConcat b), s))) ∧ ((∀ t, a ≠ .str t) → x = (.error badShape, s)))
theorem plus_iff {a b w s x} : Plus a b w s x ↔ x = plus a b w s := by
  unfold plus Plus; rw [ite_run]
  refine if_iff Iff.rfl ?_
  cases a with
  | str t =>
    have z : ((∀ u, b = .str u → x = (.ok (.str (t ++ u)), s)) ∧ ((∀ u, b ≠ .str u) → x = (.error (noConcat b), s))) ↔ x = (match b with | .str y => return .str (t ++ y) | b => raise (noConcat b) : M V) w s := by
      cases b with
      | str u => exact ⟨fun q => q.1 u rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => absurd rfl (e u)⟩⟩
      | _ => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
    exact ⟨fun q => z.1 (q.1 t rfl), fun q => ⟨fun _ e => (by cases e; exact z.2 q), fun e => absurd rfl (e t)⟩⟩
  | _ => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-- `for e in it: a = body(e, a)`, for an iterator it; n is a number of turns. -/
def forNext {A : Type} (it : V) (body : V → A → M A) : Nat → A → M A
  | 0, _ => raise fuelX
  | n + 1, a => fun w s => Else (call "next" [it] [] w s) ["StopIteration"] (fun _ s => (.ok a, s)) fun e s => Then (body e a w s) fun a s => forNext it body n a w s
/-- The StopIteration of next ends the loop; one of the body goes on. -/
def ForNext {A : Type} (it : V) (Body : V → A → S → R A → Prop) (w : World) : Nat → A → S → R A → Prop
  | 0, _, s, x => x = (.error fuelX, s)
  | n + 1, a, s, x => Or (w.ask "next" [it] s) ["StopIteration"] x (fun _ s => x = (.ok a, s)) fun e s => Got (Body e a s) x fun a s => ForNext it Body w n a s x
theorem forNext_iff {A : Type} {it Body body w} (h : ∀ e a s x, Body e a s x ↔ x = body e a w s) : ∀ n (a : A) s x, ForNext it Body w n a s x ↔ x = forNext it body n a w s
  | 0, _, _, _ => Iff.rfl
  | n + 1, _, _, _ => or_iff (fun _ _ => Iff.rfl) fun _ _ => got_iff (h _ _ _) fun _ _ => forNext_iff h n _ _ _
theorem forNext_le {A : Type} {it} {body : V → A → M A} : ∀ n a, Le (forNext it body n a) (forNext it body (n + 1) a)
  | 0, _ => le_none _
  | n + 1, a => fun w s q => by
    unfold forNext at q ⊢
    rcases e : call "next" [it] [] w s with ⟨x | b, s'⟩
    · rfl
    · rw [e] at q; exact le_bind (le_refl _) (fun _ => forNext_le n _) w s' q
/-- `if v: return a` for a truth that is needed as such -/
def truthM (v : V) : M Bool := ifM v (return true) (return false)
def TruthAt (v : V) (w : World) (s : S) (x : R Bool) : Prop := IsTrue v w s x (fun s => x = (.ok true, s)) fun s => x = (.ok false, s)
theorem truth_iff {v w s x} : TruthAt v w s x ↔ x = truthM v w s := ifM_iff (a := pure true) (b := pure false) (fun _ => Iff.rfl) fun _ => Iff.rfl
/-- `if onerror is not None: onerror(error)` -/
def tellError (onerror : V) (e : X) : M V := if onerror = .none then return .none else call "call" [onerror, excObj e]
def TellError (onerror : V) (e : X) (w : World) (s : S) (x : R V) : Prop := (onerror = .none → x = (.ok .none, s)) ∧ (¬onerror = .none → x = w.ask "call" [onerror, excObj e] s)
theorem tellError_iff {o e w s x} : TellError o e w s x ↔ x = tellError o e w s := by unfold tellError; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
theorem le_gen {m m' : M V} (h : Le m m') : Le (inGenerator m) (inGenerator m') := by
  intro w s q
  unfold inGenerator Else at q ⊢
  rcases e : m w s with ⟨x | a, s'⟩
  · by_cases z : x = fuelX
    · subst z; rw [e] at q; exact absurd rfl q
    · rw [h w s (by rw [e]; intro q; cases q; exact z rfl), e]
  · rw [h w s (by rw [e]; intro q; cases q), e]
theorem then_le {α β : Type} {a : M α} {b : M β} {k k' : α → S → R β} {w : World} {s} (h : ∀ v s, (k v s).1 ≠ .error fuelX → k' v s = k v s) (q : (Then (a w s) k).1 ≠ .error fuelX) : Then (a w s) k' = Then (a w s) k := by
  rcases e : a w s with ⟨x | v, s'⟩
  · rfl
  · rw [e] at q; exact h v s' q

/-! ### walk -/
/-- What the module has as _walk_symlinks_as_files -/
def asFiles : V := .meth (cs "os._walk_symlinks_as_files")
structure Found where
  dirs : List V := []
  nondirs : List V := []
  into : List V := []
/-- `not v` -/
def notM (v : V) : M V := ifM v (return .bool false) (return .bool true)
def NotAt (v : V) (w : World) (s : S) (x : R V) : Prop := IsTrue v w s x (fun s => x = (.ok (.bool false), s)) fun s => x = (.ok (.bool true), s)
theorem not_iff_ {v w s x} : NotAt v w s x ↔ x = notM v w s := ifM_iff (a := pure (V.bool false)) (b := pure (V.bool true)) (fun _ => Iff.rfl) fun _ => Iff.rfl
def isDirM (fl e : V) : M V := tryX (if fl = asFiles then do let a ← call "is_dir" [e] [(cs "follow_symlinks", .bool false)]; ifM a (do notM (← call "is_junction" [e])) (return a) else call "is_dir" [e]) ["OSError"] fun _ => return .bool false
/-- With the sentinel as followlinks an entry is asked without following a link, and for a junction; else it is asked once. An OSError counts as no. -/
def IsDirAt (fl e : V) (w : World) (s : S) (x : R V) : Prop := Tried
  (fun z => (fl = asFiles → On (w.ask "is_dir" [e] s [(cs "follow_symlinks", .bool false)]) z fun a s => IsTrue a w s z (fun s => On (w.ask "is_junction" [e] s) z fun j s => NotAt j w s z) fun s => z = (.ok a, s)) ∧
    (¬fl = asFiles → z = w.ask "is_dir" [e] s)) ["OSError"] x (fun _ s => x = (.ok (.bool false), s)) fun v s => x = (.ok v, s)
theorem isDir_iff {fl e w s x} : IsDirAt fl e w s x ↔ x = isDirM fl e w s := by
  unfold isDirM; rw [try_run]
  refine tried_iff (fun z => ?_) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  rw [ite_run]; simp only [bind_run, ask_run]
  exact if_iff (on_iff fun a _ => ifM_iff (a := do notM (← call "is_junction" [e])) (b := pure a) (fun _ => by simp only [bind_run, ask_run]; exact on_iff fun _ _ => not_iff_) fun _ => Iff.rfl) Iff.rfl
/-- `walk_dirs.append(entry.path)` -/
def addPath (e : V) (f : Found) : M Found := do return { f with into := f.into ++ [← call ".path" [e]] }
def AddPath (e : V) (f : Found) (w : World) (s : S) (x : R Found) : Prop := On (w.ask ".path" [e] s) x fun p s => x = (.ok { f with into := f.into ++ [p] }, s)
theorem addPath_iff {e f w s x} : AddPath e f w s x ↔ x = addPath e f w s := on_iff fun _ _ => Iff.rfl
def intoM (fl e : V) (f : Found) : M Found := ifM fl (addPath e f) do
  let l ← tryX (call "is_symlink" [e]) ["OSError"] fun _ => return .bool false
  ifM l (return f) (addPath e f)
/-- Going from the bottom: a directory is gone into when links are followed or when it is none; an OSError of the question counts as no link. -/
def IntoAt (fl e : V) (f : Found) (w : World) (s : S) (x : R Found) : Prop := IsTrue fl w s x (fun s => AddPath e f w s x) fun s =>
  let Rest (l : V) (s : S) : Prop := IsTrue l w s x (fun s => x = (.ok f, s)) fun s => AddPath e f w s x
  Or (w.ask "is_symlink" [e] s) ["OSError"] x (fun _ s => Rest (.bool false) s) Rest
theorem into_iff {fl e f w s x} : IntoAt fl e f w s x ↔ x = intoM fl e f w s := by
  refine ifM_iff (fun _ => addPath_iff) fun s => ?_
  rw [bind_run, try_run, then_tried]
  exact or_iff (fun _ _ => ifM_iff (a := pure f) (fun _ => Iff.rfl) fun _ => addPath_iff) fun _ _ => ifM_iff (a := pure f) (fun _ => Iff.rfl) fun _ => addPath_iff
def entryM (topdown fl e : V) (f : Found) : M Found := do
  let d ← isDirM fl e
  let f ← ifM d (do return { f with dirs := f.dirs ++ [← call ".name" [e]] }) (do return { f with nondirs := f.nondirs ++ [← call ".name" [e]] })
  ifM topdown (return f) (ifM d (intoM fl e f) (return f))
/-- One entry: its name goes to the directories or to the others, and with a false topdown a directory may be gone into. -/
def EntryAt (topdown fl e : V) (f : Found) (w : World) (s : S) (x : R Found) : Prop := Got (IsDirAt fl e w s) x fun d s =>
  let Rest (f : Found) (s : S) : Prop := IsTrue topdown w s x (fun s => x = (.ok f, s)) fun s => IsTrue d w s x (fun s => IntoAt fl e f w s x) fun s => x = (.ok f, s)
  IsTrue d w s x (fun s => On (w.ask ".name" [e] s) x fun n s => Rest { f with dirs := f.dirs ++ [n] } s) fun s => On (w.ask ".name" [e] s) x fun n s => Rest { f with nondirs := f.nondirs ++ [n] } s
theorem then_ifM {α β : Type} (v : V) (a b : M α) (k : α → S → R β) (w s) : Then (ifM v a b w s) k = ifM v (fun w s => Then (a w s) k) (fun w s => Then (b w s) k) w s := by
  unfold ifM; cases v <;> simp only [bind_run, ite_run, then_then, then_ite] <;> rfl
theorem entry_iff {topdown fl e f w s x} : EntryAt topdown fl e f w s x ↔ x = entryM topdown fl e f w s := by
  unfold entryM; simp only [bind_run]
  refine got_iff (fun _ => isDir_iff) fun d s => ?_
  rw [then_ifM]
  have rest : ∀ (f : Found) s, (IsTrue topdown w s x (fun s => x = (.ok f, s)) fun s => IsTrue d w s x (fun s => IntoAt fl e f w s x) fun s => x = (.ok f, s)) ↔ x = ifM topdown (return f) (ifM d (intoM fl e f) (return f)) w s :=
    fun f s => ifM_iff (a := pure f) (fun _ => Iff.rfl) fun _ => ifM_iff (b := pure f) (fun _ => into_iff) fun _ => Iff.rfl
  exact ifM_iff (fun _ => by simp only [bind_run, then_then, ask_run]; exact on_iff fun _ _ => rest _ _) fun _ => by simp only [bind_run, then_then, ask_run]; exact on_iff fun _ _ => rest _ _
/-- The end of a with block: the exit is told the exception and hides none; its own exception comes in its place. -/
def closing {α : Type} (it : V) (r : R α) (w : World) : R α := match r with
  | (.ok a, s) => Then (w.ask "__exit__" [it, .none] s) fun _ s => (.ok a, s)
  | (.error e, s) => if e = fuelX then (.error e, s) else Then (w.ask "__exit__" [it, excObj e] s) fun _ s => (.error e, s)
def Closing {α : Type} (it : V) (P : R α → Prop) (w : World) (x : R α) : Prop := ∀ r, P r → (∀ a s, r = (.ok a, s) → On (w.ask "__exit__" [it, .none] s) x fun _ s => x = (.ok a, s)) ∧
  ∀ e s, r = (.error e, s) → (e = fuelX → x = (.error e, s)) ∧ (¬e = fuelX → On (w.ask "__exit__" [it, excObj e] s) x fun _ s => x = (.error e, s))
theorem closing_iff {α : Type} {it w} {P : R α → Prop} {r x : R α} (h : ∀ z, P z ↔ z = r) : Closing it P w x ↔ x = closing it r w := by
  have k : ((∀ a s, r = (.ok a, s) → On (w.ask "__exit__" [it, .none] s) x fun _ s => x = (.ok a, s)) ∧
      ∀ e s, r = (.error e, s) → (e = fuelX → x = (.error e, s)) ∧ (¬e = fuelX → On (w.ask "__exit__" [it, excObj e] s) x fun _ s => x = (.error e, s))) ↔ x = closing it r w := by
    rcases r with ⟨e | a, s⟩
    · have z : ((e = fuelX → x = (.error e, s)) ∧ (¬e = fuelX → On (w.ask "__exit__" [it, excObj e] s) x fun _ s => x = (.error e, s))) ↔ x = closing it (.error e, s) w := if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl)
      exact ⟨fun q => z.1 (q.2 e s rfl), fun q => ⟨fun _ _ h => (by cases h), fun _ _ h => by cases h; exact z.2 q⟩⟩
    · have z : (On (w.ask "__exit__" [it, .none] s) x fun _ s => x = (.ok a, s)) ↔ x = closing it (.ok a, s) w := on_iff fun _ _ => Iff.rfl
      exact ⟨fun q => z.1 (q.1 a s rfl), fun q => ⟨fun _ _ h => (by cases h; exact z.2 q), fun _ _ h => by cases h⟩⟩
  exact ⟨fun l => k.1 (l _ ((h _).2 rfl)), fun l z hz => by rw [(h z).1 hz]; exact k.2 l⟩
def scanM (n : Nat) (topdown fl top : V) : M Found := do
  let it ← call "scandir" [top]
  let es ← call "__enter__" [it]
  fun w s => closing it ((do let i ← call "iter" [es]; forNext i (entryM topdown fl) n {} : M Found) w s) w
def ScanAt (n : Nat) (topdown fl top : V) (w : World) (s : S) (x : R Found) : Prop := On (w.ask "scandir" [top] s) x fun it s => On (w.ask "__enter__" [it] s) x fun es s =>
  Closing it (fun z => On (w.ask "iter" [es] s) z fun i s => ForNext i (fun e f s x => EntryAt topdown fl e f w s x) w n {} s z) w x
theorem scan_iff {n t fl top w s x} : ScanAt n t fl top w s x ↔ x = scanM n t fl top w s := by
  unfold scanM; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => on_iff fun _ _ => closing_iff fun _ => on_iff fun _ _ => forNext_iff (body := entryM t fl) (fun _ _ _ _ => entry_iff) _ _ _ _
theorem scan_le (n t fl top) : Le (scanM n t fl top) (scanM (n + 1) t fl top) := by
  unfold scanM
  refine le_bind (le_refl _) fun it => le_bind (le_refl _) fun es => fun w s q => ?_
  have h : Le (do let i ← call "iter" [es]; forNext i (entryM t fl) n {} : M Found) (do let i ← call "iter" [es]; forNext i (entryM t fl) (n + 1) {}) := le_bind (le_refl _) fun _ => forNext_le _ _
  by_cases z : ((do let i ← call "iter" [es]; forNext i (entryM t fl) n {} : M Found) w s).1 = .error fuelX
  · generalize (do let i ← call "iter" [es]; forNext i (entryM t fl) n {} : M Found) w s = r at q z
    rcases r with ⟨_, s'⟩; subst z; exact absurd rfl q
  · rw [h w s z]

/-- What stands on the stack: a path to go to, or what is given behind the directories below it -/
inductive Item | dir (path : V) | done (top : V) (dirs nondirs : List V)
/-- `yield top, dirs, nondirs`, with two lists that nobody else has; the caller may change them, go on, close the generator or throw an exception into it. The answer is the list of the directories. -/
def giveM (top : V) (dirs nondirs : List V) : M V := do
  let d ← newList dirs
  let f ← newList nondirs
  let _ ← call "yield" [tupleV [top, d, f]]
  return d
def GiveAt (top : V) (dirs nondirs : List V) (w : World) (s : S) (x : R V) : Prop := Got (NewList dirs w s) x fun d s => Got (NewList nondirs w s) x fun f s => On (w.ask "yield" [tupleV [top, d, f]] s) x fun _ s => x = (.ok d, s)
theorem give_iff {t d f w s x} : GiveAt t d f w s x ↔ x = giveM t d f w s := by
  unfold giveM; simp only [bind_run, ask_run]; exact got_iff (fun _ => newList_iff) fun _ _ => got_iff (fun _ => newList_iff) fun _ _ => on_iff fun _ _ => Iff.rfl
/-- `for dirname in reversed(dirs)`: the list is looked at in each turn, and one that has become shorter ends the loop. -/
def descendM (fl islink d prefix_ : V) : Nat → List Item → M (List Item)
  | 0, st => return st
  | i + 1, st => do
    match (← itemsM d)[i]? with
    | none => return st
    | some name => do
      let p ← plus prefix_ name
      let l ← ifM fl (return false) (do truthM (← call "call" [islink, p]))
      descendM fl islink d prefix_ i (if l = true then st else .dir p :: st)
/-- The names from the last to the first: each is put behind the prefix, and goes on the stack when links are followed or when islink, asked now, says no. -/
def DescendAt (fl islink d prefix_ : V) (w : World) : Nat → List Item → S → R (List Item) → Prop
  | 0, st, s, x => x = (.ok st, s)
  | i + 1, st, s, x => Items d s x fun l => (l[i]? = none → x = (.ok st, s)) ∧ ∀ name, l[i]? = some name → Got (Plus prefix_ name w s) x fun p s =>
    IsTrue fl w s x (fun s => DescendAt fl islink d prefix_ w i (.dir p :: st) s x) fun s => On (w.ask "call" [islink, p] s) x fun a s => Got (TruthAt a w s) x fun a s =>
      (a = true → DescendAt fl islink d prefix_ w i st s x) ∧ (¬a = true → DescendAt fl islink d prefix_ w i (.dir p :: st) s x)
theorem descend_iff {fl il d p w} : ∀ i st s x, DescendAt fl il d p w i st s x ↔ x = descendM fl il d p i st w s
  | 0, _, _, _ => Iff.rfl
  | i + 1, st, s, x => by
    unfold DescendAt descendM; rw [bind_run]
    refine items_iff fun l => ?_
    cases l[i]? with
    | none => exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun _ e => by cases e⟩⟩
    | some name =>
      refine Iff.trans (b := Got (Plus p name w s) x fun p' s => IsTrue fl w s x (fun s => DescendAt fl il d p w i (.dir p' :: st) s x) fun s => On (w.ask "call" [il, p'] s) x fun a s => Got (TruthAt a w s) x fun a s =>
        (a = true → DescendAt fl il d p w i st s x) ∧ (¬a = true → DescendAt fl il d p w i (.dir p' :: st) s x)) ⟨fun q => q.2 name rfl, fun q => ⟨fun e => (by cases e), fun _ e => (by cases e; exact q)⟩⟩ ?_
      simp only [bind_run]
      refine got_iff (fun _ => plus_iff) fun q s => ?_
      rw [then_ifM]
      refine ifM_iff (fun _ => descend_iff _ _ _ _) fun _ => ?_
      show _ ↔ x = Then (Then (w.ask "call" [il, q] _) fun a s => truthM a w s) _
      rw [then_then]
      refine on_iff fun _ _ => got_iff (fun _ => truth_iff) fun a s => ?_
      cases a
      · exact ⟨fun q => (descend_iff _ _ _ _).1 (q.2 (by decide)), fun q => ⟨fun e => (by cases e), fun _ => (descend_iff _ _ _ _).2 q⟩⟩
      · exact ⟨fun q => (descend_iff _ _ _ _).1 (q.1 rfl), fun q => ⟨fun _ => (descend_iff _ _ _ _).2 q, fun e => absurd rfl e⟩⟩
/-- After the yield from the top down: what the caller has left in the list -/
def belowM (fl islink join top d : V) (st : List Item) : M (List Item) := do
  if (← itemsM d) = [] then return st else do
    let e ← noneOf top
    let p ← call "call" [join, top, e]
    descendM fl islink d p (← itemsM d).length st
def BelowAt (fl islink join top d : V) (st : List Item) (w : World) (s : S) (x : R (List Item)) : Prop := Items d s x fun l => (l = [] → x = (.ok st, s)) ∧ (¬l = [] →
  Got (NoneOf top w s) x fun e s => On (w.ask "call" [join, top, e] s) x fun p s => Items d s x fun l => DescendAt fl islink d p w l.length st s x)
theorem below_iff {fl il j t d st w s x} : BelowAt fl il j t d st w s x ↔ x = belowM fl il j t d st w s := by
  unfold belowM; simp only [bind_run, ite_run]
  exact items_iff fun _ => if_iff Iff.rfl (got_iff (fun _ => noneOf_iff) fun _ _ => on_iff fun _ _ => items_iff fun _ => descend_iff _ _ _ _)
def walkGo (topdown onerror fl islink join : V) : Nat → List Item → M V
  | 0, _ => raise fuelX
  | _ + 1, [] => return .none
  | n + 1, .done t d f :: st => do let _ ← giveM t d f; walkGo topdown onerror fl islink join n st
  | n + 1, .dir top :: st => ifIs top "tuple" (tupleOf top).isSome (do let _ ← call "yield" [top]; walkGo topdown onerror fl islink join n st)
      fun w s => Else (scanM n topdown fl top w s) ["OSError"] (fun e s => (do let _ ← tellError onerror e; walkGo topdown onerror fl islink join n st : M V) w s)
        fun f s => (ifM topdown (do let d ← giveM top f.dirs f.nondirs; walkGo topdown onerror fl islink join n (← belowM fl islink join top d st)) (walkGo topdown onerror fl islink join n (f.into.map .dir ++ .done top f.dirs f.nondirs :: st)) : M V) w s
/-- The turns, for the stack with its top first. What was put there as a path may be a tuple, or an object of a subclass of tuple, as + and .path may give anything: it is given to the caller as it is, and nothing is listed for it. Every other path is listed whole. An OSError of this goes to onerror, when there is one, and the path gives nothing and is not gone into.
From the top down the path is given with its lists, and what is in the list of the directories afterwards is gone into. From the bottom up the directories below it, in the order in which they were listed, come before it. -/
def WalkGo (topdown onerror fl islink join : V) (w : World) : Nat → List Item → S → R V → Prop
  | 0, _, s, y => y = (.error fuelX, s)
  | _ + 1, [], s, y => y = (.ok .none, s)
  | n + 1, .done t d f :: st, s, y => Got (GiveAt t d f w s) y fun _ s => WalkGo topdown onerror fl islink join w n st s y
  | n + 1, .dir top :: st, s, y => IfIs top "tuple" (tupleOf top).isSome w s y (fun s => On (w.ask "yield" [top] s) y fun _ s => WalkGo topdown onerror fl islink join w n st s y) fun s => Tried (ScanAt n topdown fl top w s) ["OSError"] y (fun e s => Got (TellError onerror e w s) y fun _ s => WalkGo topdown onerror fl islink join w n st s y) fun f s =>
      IsTrue topdown w s y (fun s => Got (GiveAt top f.dirs f.nondirs w s) y fun d s => Got (BelowAt fl islink join top d st w s) y fun st s => WalkGo topdown onerror fl islink join w n st s y)
        fun s => WalkGo topdown onerror fl islink join w n (f.into.map .dir ++ .done top f.dirs f.nondirs :: st) s y
theorem walkGo_iff {t o fl il j w} : ∀ n st s y, WalkGo t o fl il j w n st s y ↔ y = walkGo t o fl il j n st w s
  | 0, _, _, _ => Iff.rfl
  | _ + 1, [], _, _ => Iff.rfl
  | n + 1, .done _ _ _ :: _, _, _ => got_iff (fun _ => give_iff) fun _ _ => walkGo_iff n _ _ _
  | n + 1, .dir _ :: _, _, _ => ifIs_iff (fun _ => on_iff fun _ _ => walkGo_iff n _ _ _) fun _ => tried_iff (fun _ => scan_iff) (fun _ _ => got_iff (fun _ => tellError_iff) fun _ _ => walkGo_iff n _ _ _) fun _ _ =>
      ifM_iff (fun _ => got_iff (fun _ => give_iff) fun _ _ => got_iff (fun _ => below_iff) fun _ _ => walkGo_iff n _ _ _) fun _ => walkGo_iff n _ _ _
theorem le_ifIs {v c o} {a a' b b' : M V} (h1 : Le a a') (h2 : Le b b') : Le (ifIs v c o a b) (ifIs v c o a' b') := by
  unfold ifIs
  by_cases k : known v = true
  · rw [if_pos k, if_pos k]; cases o; exact h2; exact h1
  · rw [if_neg k, if_neg k]
    refine le_bind (le_refl _) fun b => ?_
    by_cases t : b.truth = true
    · rw [if_pos t, if_pos t]; exact h1
    · rw [if_neg t, if_neg t]; exact h2
theorem walkGo_le {t o fl il j} : ∀ n st, Le (walkGo t o fl il j n st) (walkGo t o fl il j (n + 1) st)
  | 0, _ => le_none _
  | _ + 1, [] => le_refl _
  | n + 1, .done _ _ _ :: _ => le_bind (le_refl _) fun _ => walkGo_le n _
  | n + 1, .dir top :: st => by
    unfold walkGo
    refine le_ifIs (le_bind (le_refl _) fun _ => walkGo_le n _) fun w s q => ?_
    have k1 : ∀ e, Le (do let _ ← tellError o e; walkGo t o fl il j n st) (do let _ ← tellError o e; walkGo t o fl il j (n + 1) st) := fun _ => le_bind (le_refl _) fun _ => walkGo_le n _
    have k2 : ∀ f : Found, Le (ifM t (do let d ← giveM top f.dirs f.nondirs; walkGo t o fl il j n (← belowM fl il j top d st)) (walkGo t o fl il j n (f.into.map .dir ++ .done top f.dirs f.nondirs :: st)))
        (ifM t (do let d ← giveM top f.dirs f.nondirs; walkGo t o fl il j (n + 1) (← belowM fl il j top d st)) (walkGo t o fl il j (n + 1) (f.into.map .dir ++ .done top f.dirs f.nondirs :: st))) :=
      fun _ => le_ifM (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => walkGo_le n _) (walkGo_le n _)
    rcases e : scanM n t fl top w s with ⟨x | f, s'⟩
    · by_cases z : x = fuelX
      · subst z; rw [e] at q; exact absurd rfl q
      · rw [scan_le n t fl top w s (by rw [e]; intro h; cases h; exact z rfl), e]
        rw [e] at q; unfold Else at q ⊢; simp only at q ⊢
        split
        · rename_i c; rw [if_pos c] at q; exact k1 x w s' q
        · rfl
    · rw [scan_le n t fl top w s (by rw [e]; intro h; cases h), e]
      rw [e] at q; exact k2 f w s' q
/-- The run of the generator, from the first time that something is asked of it -/
def walk (n : Nat) (top topdown onerror fl : V) : M V := inGenerator do
  let _ ← call "sys.audit" [st "os.walk", top, topdown, onerror, fl]
  let t ← call "fspath" [top]
  let islink ← call "path.islink"
  let join ← call "path.join"
  walkGo topdown onerror fl islink join n [.dir t]
def WalkAt (n : Nat) (top topdown onerror fl : V) (w : World) (s : S) (y : R V) : Prop := Generated (fun y => On (w.ask "sys.audit" [st "os.walk", top, topdown, onerror, fl] s) y fun _ s =>
  On (w.ask "fspath" [top] s) y fun t s => On (w.ask "path.islink" [] s) y fun islink s => On (w.ask "path.join" [] s) y fun join s => WalkGo topdown onerror fl islink join w n [.dir t] s y) y
theorem walk_iff {n a b c d w s y} : WalkAt n a b c d w s y ↔ y = walk n a b c d w s := by
  refine generated_iff fun x => ?_
  simp only [bind_run, ask_run]
  exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => walkGo_iff _ _ _ _
theorem walk_le (n a b c d) : Le (walk n a b c d) (walk (n + 1) a b c d) :=
  le_gen (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => walkGo_le n _)
def walkA (n : Nat) (top : V) (topdown onerror fl : Option V) : M V := walk n top (dflt topdown (.bool true)) (dflt onerror .none) (dflt fl (.bool false))
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
