import PyLean.TextLibs.Os.Base

/-! Lib/os.py: makedirs, removedirs and renames (:222-307), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `head, tail = path.split(name)`, and `path.split(head)` when there is no tail -/
def splitTwice (name : V) (k : V → V → M V) : M V := do
  let (h, t) ← pair (← call "path.split" [name])
  ifM t (k h t) do
    let (h, t) ← pair (← call "path.split" [h])
    k h t
def SplitTwice (name : V) (w : World) (s : S) (y : R V) (K : V → V → S → Prop) : Prop := On (w.ask "path.split" [name] s) y fun p s => IsPair p s y fun h t =>
  IsTrue t w s y (fun s => K h t s) fun s => On (w.ask "path.split" [h] s) y fun p s => IsPair p s y fun h t => K h t s
theorem splitTwice_iff {n w s y K} {k : V → V → M V} (h : ∀ a b s, K a b s ↔ y = k a b w s) : SplitTwice n w s y K ↔ y = splitTwice n k w s := by
  unfold splitTwice; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => isPair_iff (k := fun p s => ifM p.2 (k p.1 p.2) (do let (h, t) ← pair (← call "path.split" [p.1]); k h t) w s) fun a b => ifM_iff (fun _ => h _ _ _) fun _ => by
    simp only [bind_run, ask_run]; exact on_iff fun _ _ => isPair_iff (k := fun p s => k p.1 p.2 w s) fun _ _ => h _ _ _

/-! ### makedirs (:222-259) -/
/-- `try: mkdir(name, mode) except OSError: if not exist_ok or not path.isdir(name): raise` -/
def make (name mode existOk : V) : M V := tryX (do let _ ← call "mkdir" [name, mode]; return .none) ["OSError"] fun e =>
  ifM existOk (do ifM (← call "path.isdir" [name]) (return .none) (raise e)) (raise e)
def MakeAt (name mode existOk : V) (w : World) (s : S) (y : R V) : Prop := Or (w.ask "mkdir" [name, mode] s) ["OSError"] y
  (fun e s => IsTrue existOk w s y (fun s => On (w.ask "path.isdir" [name] s) y fun d s => IsTrue d w s y (fun s => y = (.ok .none, s)) fun s => y = (.error e, s)) fun s => y = (.error e, s)) fun _ s => y = (.ok .none, s)
theorem make_iff {a b c w s y} : MakeAt a b c w s y ↔ y = make a b c w s := by
  have e : make a b c w s = Else (w.ask "mkdir" [a, b] s) ["OSError"] (fun e s => ifM c (do ifM (← call "path.isdir" [a]) (return .none) (raise e)) (raise e) w s) fun _ s => (.ok .none, s) := by
    unfold make; rw [try_else]; simp only [bind_run, ask_run]; rcases w.ask "mkdir" [a, b] s with ⟨_ | _, _⟩ <;> rfl
  rw [e]
  refine or_iff (fun e s => ?_) fun _ _ => Iff.rfl
  refine ifM_iff (a := do ifM (← call "path.isdir" [a]) (pure V.none) (raise e)) (b := raise e) (fun s => ?_) fun _ => Iff.rfl
  simp only [bind_run, ask_run]
  exact on_iff fun _ _ => ifM_iff (a := pure V.none) (b := raise e) (fun _ => Iff.rfl) fun _ => Iff.rfl
/-- `cdir`: `os.curdir`, as bytes when the tail is bytes -/
def cdirOf (tail : V) : M V := do
  let c ← nameM "curdir"
  if isObj tail = true then do
    let b ← call "isinstance" [tail, .meth (cs "bytes")]
    if b.truth = true then call "bytes" [c, st "ASCII"] else return c
  else return c
def CdirAt (tail : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := OfName s "curdir" y fun c =>
  (isObj tail = true → On (w.ask "isinstance" [tail, .meth (cs "bytes")] s) y fun b s => (b.truth = true → On (w.ask "bytes" [c, st "ASCII"] s) y K) ∧ (¬b.truth = true → K c s)) ∧ (¬isObj tail = true → K c s)
theorem cdir_iff {t w s y} {K : V → S → Prop} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : CdirAt t w s y K ↔ y = Then (cdirOf t w s) k := by
  unfold cdirOf; simp only [bind_run, ite_run, ask_run, then_then, then_ite]
  exact ofName_iff fun _ => if_iff (on_iff fun _ _ => if_iff (on_iff h) (h _ _)) (h _ _)
/-- One call, with inner for the call of makedirs inside -/
def makedirsBody (inner : V → V → V → V → M V) (name mode existOk parentMode : V) : M V := splitTwice name fun head tail =>
  ifM head (ifM tail (do ifM (← call "path.exists" [head]) (make name mode existOk) (do
    let _ ← tryX (if parentMode = .none then inner head (.int 511) existOk .none else inner head parentMode existOk parentMode) ["FileExistsError"] fun _ => return .none
    let c ← cdirOf tail
    sameM tail c (return .none) (make name mode existOk))) (make name mode existOk)) (make name mode existOk)
/-- n is a number of nested calls. -/
def makedirs : Nat → V → V → V → V → M V
  | 0 => fun _ _ _ _ => raise fuelX
  | n + 1 => makedirsBody (makedirs n)
/-- With a head and a tail, and no such head, the head is made first: with parent_mode as both of its modes, or with the default modes when this is None; that another one has made it is no error.
Then a tail that is the current directory ends the call. Else, and in all other cases, the directory is made with mode; an OSError counts for nothing when exist_ok is true and it is a directory. -/
def MakedirsBody (Inner : V → V → V → V → S → R V → Prop) (name mode existOk parentMode : V) (w : World) (s : S) (y : R V) : Prop := SplitTwice name w s y fun head tail s =>
  IsTrue head w s y (fun s => IsTrue tail w s y (fun s => On (w.ask "path.exists" [head] s) y fun e s => IsTrue e w s y (fun s => MakeAt name mode existOk w s y) fun s =>
    Tried (fun z => (parentMode = .none → Inner head (.int 0o777) existOk .none s z) ∧ (¬parentMode = .none → Inner head parentMode existOk parentMode s z)) ["FileExistsError"] y
      (fun _ s => CdirAt tail w s y fun c s => Same tail c w s y (fun s => y = (.ok .none, s)) fun s => MakeAt name mode existOk w s y)
      (fun _ s => CdirAt tail w s y fun c s => Same tail c w s y (fun s => y = (.ok .none, s)) fun s => MakeAt name mode existOk w s y))
    fun s => MakeAt name mode existOk w s y) fun s => MakeAt name mode existOk w s y
def MakedirsAt : Nat → V → V → V → V → World → S → R V → Prop
  | 0 => fun _ _ _ _ _ s y => y = (.error fuelX, s)
  | n + 1 => fun name mode existOk parentMode w => MakedirsBody (fun a b c d s y => MakedirsAt n a b c d w s y) name mode existOk parentMode w
theorem try_then {α β : Type} (m : M α) (c) (h : X → M α) (k : α → S → R β) (w s) : Then (tryX m c h w s) k = Else (m w s) c (fun e s => Then (h e w s) k) k := by
  rw [try_else]; rcases m w s with ⟨e | a, s⟩ <;> simp only [Else]
  · split <;> rfl
  · rfl
theorem makedirs_iff {n a b c d w s y} : MakedirsAt n a b c d w s y ↔ y = makedirs n a b c d w s := by
  induction n generalizing a b c d s y with
  | zero => exact Iff.rfl
  | succ n ih =>
    show MakedirsBody (fun a b c d s y => MakedirsAt n a b c d w s y) a b c d w s y ↔ y = makedirsBody (makedirs n) a b c d w s
    unfold MakedirsBody makedirsBody
    have rest : ∀ t s, (CdirAt t w s y fun x s => Same t x w s y (fun s => y = (.ok .none, s)) fun s => MakeAt a b c w s y) ↔ y = Then (cdirOf t w s) fun x s => sameM t x (return .none) (make a b c) w s :=
      fun t s => cdir_iff fun _ _ => sameM_iff (fun _ => Iff.rfl) fun _ => make_iff
    refine splitTwice_iff fun h t s => ifM_iff (fun s => ifM_iff (fun s => ?_) fun _ => make_iff) fun _ => make_iff
    simp only [bind_run, ask_run]
    refine on_iff fun e s => ifM_iff (fun _ => make_iff) fun s => ?_
    simp only [bind_run, try_then, ite_run]
    exact tried_iff (fun z => if_iff ih ih) (fun _ s => rest t s) fun _ s => rest t s
theorem makedirs_settled {a b c d} : Settled fun n => makedirs n a b c d := by
  have h : ∀ n a b c d, Le (makedirs n a b c d) (makedirs (n + 1) a b c d) := by
    intro n
    induction n with
    | zero => intro a b c d; exact le_none _
    | succ n ih =>
      intro a b c d
      have k : ∀ h t, Le (ifM h (ifM t (do ifM (← call "path.exists" [h]) (make a b c) (do
          let _ ← tryX (if d = .none then makedirs n h (.int 511) c .none else makedirs n h d c d) ["FileExistsError"] fun _ => return .none
          let x ← cdirOf t
          sameM t x (return .none) (make a b c))) (make a b c)) (make a b c)) (ifM h (ifM t (do ifM (← call "path.exists" [h]) (make a b c) (do
          let _ ← tryX (if d = .none then makedirs (n + 1) h (.int 511) c .none else makedirs (n + 1) h d c d) ["FileExistsError"] fun _ => return .none
          let x ← cdirOf t
          sameM t x (return .none) (make a b c))) (make a b c)) (make a b c)) := fun h t =>
        le_ifM (le_ifM (le_bind (le_refl _) fun _ => le_ifM (le_refl _) (le_bind (le_try (by decide +kernel) (le_ite (ih _ _ _ _) (ih _ _ _ _)) fun _ => le_refl _) fun _ => le_refl _)) (le_refl _)) (le_refl _)
      show Le (makedirsBody (makedirs n) a b c d) (makedirsBody (makedirs (n + 1)) a b c d)
      unfold makedirsBody splitTwice
      exact le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifM (k _ _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => k _ _)
  exact settled fun n => h n a b c d
def makedirsA (n : Nat) (name : V) (mode existOk parentMode : Option V) : M V := makedirs n name (dflt mode (.int 511)) (dflt existOk (.bool false)) (dflt parentMode .none)

/-! ### removedirs, renames (:261-307) -/
/-- `while head and tail: try: rmdir(head) except OSError: break; head, tail = path.split(head)` -/
def prune : Nat → V → V → M V
  | 0, _, _ => raise fuelX
  | n + 1, h, t => ifM h (ifM t (fun w s => Else (call "rmdir" [h] [] w s) ["OSError"] (fun _ s => (.ok .none, s)) fun _ s => (do let (h, t) ← pair (← call "path.split" [h]); prune n h t) w s) (return .none)) (return .none)
/-- While there are a head and a tail, the head is removed and split; an OSError of the removal ends this. -/
def PruneAt : Nat → V → V → World → S → R V → Prop
  | 0 => fun _ _ _ s y => y = (.error fuelX, s)
  | n + 1 => fun h t w s y => IsTrue h w s y (fun s => IsTrue t w s y (fun s => Or (w.ask "rmdir" [h] s) ["OSError"] y (fun _ s => y = (.ok .none, s)) fun _ s =>
      On (w.ask "path.split" [h] s) y fun p s => IsPair p s y fun h t => PruneAt n h t w s y) fun s => y = (.ok .none, s)) fun s => y = (.ok .none, s)
theorem prune_iff {n h t w s y} : PruneAt n h t w s y ↔ y = prune n h t w s := by
  induction n generalizing h t s with
  | zero => exact Iff.rfl
  | succ n ih =>
    unfold prune PruneAt
    refine ifM_iff (b := pure V.none) (fun _ => ifM_iff (b := pure V.none) (fun _ => or_iff (fun _ _ => Iff.rfl) fun _ _ => ?_) fun _ => Iff.rfl) fun _ => Iff.rfl
    simp only [bind_run, ask_run]; exact on_iff fun _ _ => isPair_iff (k := fun p s => prune n p.1 p.2 w s) fun _ _ => ih
theorem prune_le (n) : ∀ h t, Le (prune n h t) (prune (n + 1) h t) := by
  induction n with
  | zero => intro h t; exact le_none _
  | succ n ih =>
    intro h t
    unfold prune
    refine le_ifM (le_ifM (fun w s q => ?_) (le_refl _)) (le_refl _)
    rcases e : call "rmdir" [h] [] w s with ⟨x | a, s'⟩
    · rfl
    · rw [e] at q; exact le_bind (le_refl _) (fun _ => le_bind (le_refl _) fun _ => ih _ _) w s' q
def removedirs (n : Nat) (name : V) : M V := do let _ ← call "rmdir" [name]; splitTwice name (prune n)
def RemovedirsAt (n : Nat) (name : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "rmdir" [name] s) y fun _ s => SplitTwice name w s y fun h t s => PruneAt n h t w s y
theorem removedirs_iff {n a w s y} : RemovedirsAt n a w s y ↔ y = removedirs n a w s := by
  unfold removedirs; simp only [bind_run]; exact on_iff fun _ _ => splitTwice_iff fun _ _ _ => prune_iff
theorem removedirs_le (n a) : Le (removedirs n a) (removedirs (n + 1) a) := by
  unfold removedirs splitTwice
  exact le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifM (prune_le _ _ _) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => prune_le _ _ _)
def renamesEnd (n : Nat) (old new : V) : M V := do
  let _ ← call "rename" [old, new]
  let (h, t) ← pair (← call "path.split" [old])
  ifM h (ifM t (tryX (removedirs n h) ["OSError"] fun _ => return .none) (return .none)) (return .none)
def renames (n : Nat) (old new : V) : M V := do
  let (h, t) ← pair (← call "path.split" [new])
  ifM h (ifM t (do ifM (← call "path.exists" [h]) (renamesEnd n old new) (do let _ ← makedirsA n h none none none; renamesEnd n old new)) (renamesEnd n old new)) (renamesEnd n old new)
/-- The rename; then the head of the old name is removed as by removedirs, and an OSError of this counts for nothing. -/
def RenamesEnd (n : Nat) (old new : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "rename" [old, new] s) y fun _ s => On (w.ask "path.split" [old] s) y fun p s => IsPair p s y fun h t =>
  IsTrue h w s y (fun s => IsTrue t w s y (fun s => Tried (RemovedirsAt n h w s) ["OSError"] y (fun _ s => y = (.ok .none, s)) fun _ s => y = (.ok .none, s)) fun s => y = (.ok .none, s)) fun s => y = (.ok .none, s)
/-- Before it, the head of the new name is made with the default modes when it is not there. -/
def RenamesAt (n : Nat) (old new : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "path.split" [new] s) y fun p s => IsPair p s y fun h t => IsTrue h w s y (fun s => IsTrue t w s y (fun s => On (w.ask "path.exists" [h] s) y fun e s =>
  IsTrue e w s y (fun s => RenamesEnd n old new w s y) fun s => Step (MakedirsAt n h (.int 0o777) (.bool false) .none w s) y fun _ s => RenamesEnd n old new w s y) fun s => RenamesEnd n old new w s y) fun s => RenamesEnd n old new w s y
theorem prune_none {n h t w s v s'} (e : prune n h t w s = (.ok v, s')) : v = .none := by
  have step : ∀ {x : V} {a b : M V}, (∀ {s v s'}, a w s = (.ok v, s') → v = .none) → (∀ {s v s'}, b w s = (.ok v, s') → v = .none) → ∀ {s v s'}, ifM x a b w s = (.ok v, s') → v = .none := by
    intro x a b h1 h2 s v s' e
    have : ∀ {c : Prop} [Decidable c] {s}, (if c then a else b) w s = (.ok v, s') → v = .none := by intro c _ s e; split at e <;> first | exact h1 e | exact h2 e
    unfold ifM at e
    split at e
    · rename_i n
      simp only [bind_run] at e
      rcases g : call "bool" [.obj n] [] w s with ⟨_ | _, _⟩ <;> rw [g] at e
      · cases e
      · exact this e
    · exact this e
  have no : ∀ {s v s'}, (return .none : M V) w s = (.ok v, s') → v = .none := by intro s v s' e; cases e; rfl
  induction n generalizing h t s v s' with
  | zero => cases e
  | succ n ih =>
    unfold prune at e
    refine step (step (fun {s v s'} e => ?_) no) no e
    rcases g : call "rmdir" [h] [] w s with ⟨x | a, z⟩
    · rw [g] at e; simp only [Else] at e; split at e <;> cases e; rfl
    · rw [g] at e
      simp only [Else, bind_run] at e
      rcases g : call "path.split" [h] [] w z with ⟨_ | p, z⟩
      · rw [g] at e; cases e
      · rw [g] at e; simp only [then_ok] at e
        rcases g : pair p w z with ⟨_ | p, z⟩ <;> rw [g] at e
        · cases e
        · exact ih e
theorem removedirs_none {n a w s v s'} (e : removedirs n a w s = (.ok v, s')) : v = .none := by
  unfold removedirs splitTwice at e
  simp only [bind_run] at e
  rcases g : call "rmdir" [a] [] w s with ⟨_ | _, s1⟩ <;> rw [g] at e
  · cases e
  simp only [then_ok] at e
  rcases g : call "path.split" [a] [] w s1 with ⟨_ | p, s2⟩ <;> rw [g] at e
  · cases e
  simp only [then_ok] at e
  rcases g : pair p w s2 with ⟨_ | ⟨h, t⟩, s3⟩ <;> rw [g] at e
  · cases e
  simp only [then_ok] at e
  have last : ∀ {s}, (do let (h, t) ← pair (← call "path.split" [h]); prune n h t : M V) w s = (.ok v, s') → v = .none := by
    intro s e
    simp only [bind_run] at e
    rcases g : call "path.split" [h] [] w s with ⟨_ | p, s2⟩ <;> rw [g] at e
    · cases e
    simp only [then_ok] at e
    rcases g : pair p w s2 with ⟨_ | ⟨h, t⟩, s3⟩ <;> rw [g] at e
    · cases e
    exact prune_none e
  unfold ifM at e
  split at e
  · rename_i m
    simp only [bind_run] at e
    rcases g : call "bool" [.obj m] [] w s3 with ⟨_ | b, s4⟩ <;> rw [g] at e
    · cases e
    simp only [then_ok] at e
    split at e <;> first | exact prune_none e | exact last e
  · split at e <;> first | exact prune_none e | exact last e
theorem renamesEnd_iff {n a b w s y} : RenamesEnd n a b w s y ↔ y = renamesEnd n a b w s := by
  unfold renamesEnd; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => on_iff fun _ _ => isPair_iff (k := fun p s => ifM p.1 (ifM p.2 (tryX (removedirs n p.1) ["OSError"] fun _ => return .none) (return .none)) (return .none) w s) fun h t => ifM_iff (fun _ => ifM_iff (fun s => by
    have : tryX (removedirs n h) ["OSError"] (fun _ => return .none) w s = Else (removedirs n h w s) ["OSError"] (fun _ s => (.ok .none, s)) fun _ s => (.ok .none, s) := by
      rw [try_else]; rcases e : removedirs n h w s with ⟨_ | v, s'⟩
      · rfl
      · rw [removedirs_none e]; rfl
    rw [this]; exact tried_iff (fun _ => removedirs_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ => Iff.rfl) fun _ => Iff.rfl
theorem renames_iff {n a b w s y} : RenamesAt n a b w s y ↔ y = renames n a b w s := by
  unfold renames; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => isPair_iff (k := fun p s => ifM p.1 (ifM p.2 (do ifM (← call "path.exists" [p.1]) (renamesEnd n a b) (do let _ ← makedirsA n p.1 none none none; renamesEnd n a b)) (renamesEnd n a b)) (renamesEnd n a b) w s) fun _ _ =>
    ifM_iff (fun _ => ifM_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => ifM_iff (fun _ => renamesEnd_iff) fun _ => by simp only [bind_run]; exact step_iff (fun _ => makedirs_iff) fun _ _ => renamesEnd_iff) fun _ => renamesEnd_iff) fun _ => renamesEnd_iff
theorem renames_le (n a b) : Le (renames n a b) (renames (n + 1) a b) := by
  have e : Le (renamesEnd n a b) (renamesEnd (n + 1) a b) := by
    unfold renamesEnd
    exact le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifM (le_ifM (le_try (by decide +kernel) (removedirs_le _ _) fun _ => le_refl _) (le_refl _)) (le_refl _)
  unfold renames
  exact le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifM (le_ifM (le_bind (le_refl _) fun _ => le_ifM e (le_bind (makedirs_settled n (n + 1) (by omega)) fun _ => e)) e) e
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
