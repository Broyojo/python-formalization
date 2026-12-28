import PyLean.CoreLibs.SubprocMod.Exec

/-! What `Popen._execute_child` does, for any arguments and any outside: the values that it computes, each by what they are and not by how they are made, and the order of the calls with every way out. -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace PyLean.CoreLibs.SubprocMod.Exec

/-! ### `args` and `executable` -/

/-- The items that `args` stands for: a text, bytes, or (without a shell) a path is one item. -/
def Items (c : In) (l : List Obj) : Prop :=
  (∃ t, c.args = .obj (.text t) ∧ l = [.text t]) ∨ (∃ b, c.args = .obj (.bytes b) ∧ l = [.bytes b]) ∨
  (∃ i ty a, c.args = .obj (.path i ty a) ∧ c.shell.truth = false ∧ l = [.path i ty a]) ∨ c.args = .seq l none

def shOf (android : Bool) : Obj := .text (if android then tx "/system/bin/sh" else tx "/bin/sh")

structure ArgsLaw (f : Bool → In → R (List Obj × Obj)) : Prop where
  /-- Without a shell the program is the first item, unless `executable` is given. -/
  plain : ∀ a c x l, c.shell.truth = false → c.executable = .none → Items c (x :: l) → f a c = .ok (x :: l, x)
  given : ∀ a c l, c.shell.truth = false → c.executable ≠ .none → Items c l → f a c = .ok (l, c.executable)
  empty : ∀ a c, c.shell.truth = false → c.executable = .none → Items c [] → f a c = .error (.py (tx "IndexError") [.text (tx "list index out of range")])
  /-- With a shell it is `/bin/sh -c item...`, and a true `executable` takes the place of `/bin/sh`. -/
  shell : ∀ a c l, c.shell.truth = true → c.executable = .none → Items c l → f a c = .ok (shOf a :: .text (tx "-c") :: l, shOf a)
  shellGiven : ∀ a c l, c.shell.truth = true → c.executable.truth = true → Items c l → f a c = .ok (c.executable :: .text (tx "-c") :: l, c.executable)
  shellEmpty : ∀ a c l, c.shell.truth = true → c.executable ≠ .none → c.executable.truth = false → Items c l → f a c = .ok (shOf a :: .text (tx "-c") :: l, c.executable)
  shellPath : ∀ a c i ty p, c.shell.truth = true → c.args = .obj (.path i ty p) → f a c = .error (.py (tx "TypeError") [.text (tx "path-like args is not allowed when shell is true")])
  noList : ∀ a c o, c.args = .obj o → (∀ t, o ≠ .text t) → (∀ b, o ≠ .bytes b) → (∀ i ty p, o ≠ .path i ty p) →
    f a c = .error (.py (tx "TypeError") [.text (tx "'" ++ o.ty ++ tx "' object is not iterable")])
  iter : ∀ a c l e, c.args = .seq l (some e) → f a c = .error (.ext e false)

theorem argList_items {c : In} {l : List Obj} (h : Items c l) : argList c.args c.shell = .ok l := by
  rcases h with ⟨t, h, rfl⟩ | ⟨b, h, rfl⟩ | ⟨i, ty, a, h, hs, rfl⟩ | h
  · rw [h]; rfl
  · rw [h]; rfl
  · rw [h]; simp [argList, hs]
  · rw [h]; rfl

theorem truth_none : Obj.truth .none = false := rfl
theorem args_law : ArgsLaw prep where
  plain a c x l hs he hi := by simp [prep, argList_items hi, withShell, hs, he]
  given a c l hs he hi := by simp [prep, argList_items hi, withShell, hs, he]
  empty a c hs he hi := by simp [prep, argList_items hi, withShell, hs, he]
  shell a c l hs he hi := by cases a <;> simp [prep, argList_items hi, withShell, hs, he, shOf, truth_none]
  shellGiven a c l hs he hi := by
    have : c.executable ≠ .none := fun h => by rw [h] at he; cases he
    simp [prep, argList_items hi, withShell, hs, he, this]
  shellEmpty a c l hs he hf hi := by cases a <;> simp [prep, argList_items hi, withShell, hs, he, hf, shOf]
  shellPath a c i ty p hs h := by simp [prep, h, argList, hs, typeErr]
  noList a c o h h1 h2 h3 := by
    rw [prep, h]
    cases o with
    | text t => exact absurd rfl (h1 t)
    | bytes t => exact absurd rfl (h2 t)
    | path i t p => exact absurd rfl (h3 i t p)
    | _ => rfl
  iter a c l e h := by simp [prep, h, argList]

/-! ### The choice of posix_spawn -/

/-- The name has a slash. -/
def Slash (o : Obj) : Prop := ∃ p, (fspath o = .ok (.inl p) ∨ fspath o = .ok (.inr p)) ∧ 47 ∈ p
/-- What posix_spawn cannot do is not asked for, but for the umask. -/
structure Simple (closeFrom : Bool) (c : In) : Prop where
  preexec : c.preexec = .none
  closeFds : c.closeFds.truth = true → closeFrom = true
  pass : c.pass = []
  cwd : c.cwd = .none
  stdin : c.ends.p2cread = -1 ∨ 2 < c.ends.p2cread
  stdout : c.ends.c2pwrite = -1 ∨ 2 < c.ends.c2pwrite
  stderr : c.ends.errwrite = -1 ∨ 2 < c.ends.errwrite
  session : c.session.truth = false
  group : c.group = .int (-1)
  gid : c.gid = .none
  gids : c.gids = .none
  uid : c.uid = .none
/-- `umask < 0`: an int under 0, or an object that says so, as -1.0 -/
def BelowZero (o : Obj) : Prop := (∃ i, o = .int i ∧ i < 0) ∨ ∃ id ty t, o = .other id ty t (.answer true)
/-- `umask < 0` raises: the exception of the object's own comparison; for an object without one, that is no int or bool, the TypeError with its type. -/
def NoOrder (o : Obj) (e : Exc) : Prop := (∃ id ty t n, o = .other id ty t (.raises n) ∧ e = .ext n false) ∨
  ((∀ i, o ≠ .int i) ∧ (∀ b, o ≠ .bool b) ∧ (∀ id ty t b, o ≠ .other id ty t (.answer b)) ∧ (∀ id ty t n, o ≠ .other id ty t (.raises n)) ∧
    e = .py (tx "TypeError") [.text (tx "'<' not supported between instances of '" ++ o.ty ++ tx "' and 'int'")])
structure SpawnLaw (f : Bool → Bool → In → Obj → R Bool) : Prop where
  yes : ∀ p q c x, f p q c x = .ok true ↔ p = true ∧ Slash x ∧ Simple q c ∧ BelowZero c.umask
  bad : ∀ p q c x e, f p q c x = .error e ↔ p = true ∧ (fspath x = .error e ∨ Slash x ∧ Simple q c ∧ NoOrder c.umask e)

theorem dropWhile_nil {p : Nat → Bool} {l : List Nat} : l.dropWhile p = [] ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true
    · simp [List.dropWhile_cons, h, ih]
    · simp [List.dropWhile_cons, h]
theorem dirname_nil (p : List Nat) : (dirnameL p).isEmpty = true ↔ 47 ∉ p := by
  have key : (p.reverse.dropWhile (· != 47)) = [] ↔ 47 ∉ p := by
    rw [dropWhile_nil]
    constructor
    · intro h hm; simpa using h 47 (List.mem_reverse.2 hm)
    · intro h x hx
      have : x ≠ 47 := fun e => h (e ▸ List.mem_reverse.1 hx)
      simpa using this
  unfold dirnameL
  dsimp only
  rw [List.isEmpty_iff]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
    constructor
    · intro h
      exfalso
      have h := List.reverse_eq_nil_iff.1 h
      rw [dropWhile_nil] at h
      have : ((p.reverse.dropWhile (· != 47)).reverse.all (· == 47)) = true := by
        rw [List.all_eq_true]; intro x hx; exact h x (List.mem_reverse.2 hx)
      rw [this] at hc; exact absurd hc.2 (by decide)
    · intro h; exact absurd (List.reverse_eq_nil_iff.2 (key.2 h)) hc.1
  · rw [List.reverse_eq_nil_iff]; exact key

theorem hasDir_cases (x : Obj) : (∃ e, fspath x = .error e ∧ hasDir x = .error e) ∨ (Slash x ∧ hasDir x = .ok true ∧ ∀ e, fspath x ≠ .error e) ∨
    (¬Slash x ∧ hasDir x = .ok false ∧ ∀ e, fspath x ≠ .error e) := by
  unfold hasDir Slash
  rcases h : fspath x with e | (p | p)
  · exact .inl ⟨e, rfl, rfl⟩
  all_goals
    right
    by_cases hp : 47 ∈ p
    · left
      refine ⟨⟨p, by simp, hp⟩, ?_, by simp⟩
      have : (dirnameL p).isEmpty = false := by
        rcases hh : (dirnameL p).isEmpty
        · rfl
        · exact absurd hp ((dirname_nil p).1 hh)
      simp [this]
    · right
      refine ⟨?_, by simp [(dirname_nil p).2 hp], by simp⟩
      rintro ⟨q, hq, hm⟩
      simp at hq; exact hp (hq ▸ hm)

theorem minus1 (o : Obj) : o.isMinus1 = true ↔ o = .int (-1) := by cases o <;> simp [Obj.isMinus1]
def simpleB (q : Bool) (c : In) : Bool := c.preexec == .none && (!c.closeFds.truth || q) && c.pass.isEmpty && c.cwd == .none
      && (c.ends.p2cread == -1 || decide (c.ends.p2cread > 2)) && (c.ends.c2pwrite == -1 || decide (c.ends.c2pwrite > 2))
      && (c.ends.errwrite == -1 || decide (c.ends.errwrite > 2)) && !c.session.truth && c.group.isMinus1
      && c.gid == .none && c.gids == .none && c.uid == .none
theorem simple_iff (q : Bool) (c : In) : simpleB q c = true ↔ Simple q c := by
  simp only [simpleB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', minus1, List.isEmpty_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨h1, fun h => h2.resolve_left (by simp [h]), h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1, ?_⟩, h.3⟩, h.4⟩, h.5⟩, h.6⟩, h.7⟩, h.8⟩, h.9⟩, h.10⟩, h.11⟩, h.12⟩
    rcases hh : c.closeFds.truth
    · exact .inl rfl
    · exact .inr (h.2 hh)
theorem neg_true (o : Obj) : o.neg = .ok true ↔ BelowZero o := by
  cases o with
  | other id ty t lt => cases lt <;> simp [Obj.neg, BelowZero]
  | _ => simp [Obj.neg, BelowZero]
theorem neg_error (o : Obj) (e : Exc) : o.neg = .error e ↔ NoOrder o e := by
  cases o with
  | other id ty t lt =>
    cases lt with
    | none =>
      constructor
      · intro h; cases h; exact .inr ⟨by simp, by simp, by simp, by simp, rfl⟩
      · rintro (⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, rfl⟩)
        · cases h
        · rfl
    | answer b =>
      constructor
      · intro h; cases h
      · rintro (⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩)
        · cases h
        · exact absurd rfl (h _ _ _ _)
    | raises n =>
      constructor
      · intro h; cases h; exact .inl ⟨_, _, _, _, rfl, rfl⟩
      · rintro (⟨_, _, _, _, h, rfl⟩ | ⟨_, _, _, h, _⟩)
        · cases h; rfl
        · exact absurd rfl (h _ _ _ _)
  | _ => simp [Obj.neg, NoOrder, eq_comm]

theorem canSpawn_eq (p q : Bool) (c : In) (x : Obj) : canSpawn p q c x = if p = false then .ok false else match hasDir x with
    | .error e => .error e | .ok d => if (d && simpleB q c) = true then c.umask.neg else .ok false := by
  unfold canSpawn
  cases p
  · rfl
  · rcases hasDir x with e | d
    · rfl
    · simp only [simpleB, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_assoc, reduceCtorEq]
theorem spawn_law : SpawnLaw canSpawn := by
  constructor
  · intro p q c x
    rw [canSpawn_eq]
    cases p
    · simp
    · rcases hasDir_cases x with ⟨e, h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h2]
      · simp only [reduceCtorEq, ite_false, false_iff]; rintro ⟨_, ⟨p, h, _⟩, _⟩; rw [h1] at h; simp at h
      · simp only [reduceCtorEq, ite_false]
        by_cases hs : Simple q c
        · rw [if_pos (by rw [(simple_iff q c).2 hs]; rfl), neg_true]; simp [h1, hs]
        · rw [if_neg (fun h => hs ((simple_iff q c).1 (by simpa using h)))]; simp [hs]
      · simp [h1]
  · intro p q c x e
    rw [canSpawn_eq]
    cases p
    · simp
    · rcases hasDir_cases x with ⟨e', h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h2]
      · have : ¬Slash x := by rintro ⟨p, h, _⟩; rw [h1] at h; simp at h
        simp [h1, this]
      · simp only [reduceCtorEq, ite_false]
        by_cases hs : Simple q c
        · rw [if_pos (by rw [(simple_iff q c).2 hs]; rfl), neg_error]; simp [h1, hs, h3]
        · rw [if_neg (fun h => hs ((simple_iff q c).1 (by simpa using h)))]; simp [hs, h3]
      · simp [h1, h3]
end PyLean.CoreLibs.SubprocMod.Exec
