import PyLean.CoreLibs.SubprocMod.ExecLaw

/-! `Popen._execute_child`: what `_fork_exec` gets (:2071-2106). -/

set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SubprocMod.Exec

/-- `e` holds for the two lists place by place. -/
inductive Each {α β : Type} (e : α → β → Prop) : List α → List β → Prop
  | nil : Each e [] []
  | cons {a b l m} : e a b → Each e l m → Each e (a :: l) (b :: m)

/-- `s` is the entry `name=value` of a pair. -/
def Entry1 (p : Obj × Obj) (s : Bs) : Prop := ∃ k v, fsencode p.1 = .ok k ∧ 61 ∉ k ∧ fsencode p.2 = .ok v ∧ s = k ++ 61 :: v
/-- What a pair is refused with. -/
def Refused (p : Obj × Obj) (e : Exc) : Prop :=
  fsencode p.1 = .error e ∨ (∃ k, fsencode p.1 = .ok k ∧ 61 ∈ k ∧ e = .py (tx "ValueError") [.text (tx "illegal environment variable name")]) ∨
  ∃ k, fsencode p.1 = .ok k ∧ 61 ∉ k ∧ fsencode p.2 = .error e
/-- The list for the environment: None for None. -/
def EnvGives : Option Env → Option (List Bs) → Prop
  | none, r => r = none
  | some env, r => ∃ l, r = some l ∧ Each Entry1 env l
/-- The first pair that is refused decides. -/
def EnvFails (env : Option Env) (e : Exc) : Prop := ∃ a p b, env = some (a ++ p :: b) ∧ (∃ l, Each Entry1 a l) ∧ Refused p e

/-- The object that is the search path: `os.environ['PATH']` for no `env`; else the value of `'PATH'`, or if that is missing or None the value of `b'PATH'`. None if there is nothing. -/
def pathObj (environ : Option Txt) : Option Env → Obj
  | none => (environ.map Obj.text).getD .none
  | some env => match env.lookup (.text (tx "PATH")) with
    | none | some .none => (env.lookup (.bytes (tx "PATH"))).getD .none
    | some o => o
/-- Both are given. -/
def BothPaths (env : Option Env) : Prop := ∃ l o b, env = some l ∧ l.lookup (.text (tx "PATH")) = some o ∧ o ≠ .none ∧ l.lookup (.bytes (tx "PATH")) = some b
def join58 : List (List Nat) → List Nat
  | [] => []
  | [a] => a
  | a :: b :: l => a ++ 58 :: join58 (b :: l)
/-- `l` are the parts of `t` between its colons. -/
def Parts (t : List Nat) (l : List (List Nat)) : Prop := l ≠ [] ∧ (∀ d ∈ l, 58 ∉ d) ∧ join58 l = t
/-- The file for the program `x` in the directory `d`: `x` itself for an empty one, and one slash between. -/
def InDir (x d y : Bs) : Prop := (d = [] ∧ y = x) ∨ (d.getLast? = some 47 ∧ y = d ++ x) ∨ (d ≠ [] ∧ d.getLast? ≠ some 47 ∧ y = d ++ 47 :: x)
def InDirT (x : Bs) (d : Txt) (y : Bs) : Prop := ∃ b, encode d = .ok b ∧ InDir x b y
/-- The files that are tried for the program `x`: itself if it has a slash; else one in each directory of the search path, `/bin` and `/usr/bin` if there is none. -/
def Files (environ : Option Txt) (env : Option Env) (x : Bs) (l : List Bs) : Prop :=
  (47 ∈ x ∧ l = [x]) ∨ (47 ∉ x ∧ ¬BothPaths env ∧ (
    (pathObj environ env = .none ∧ l = [tx "/bin/" ++ x, tx "/usr/bin/" ++ x]) ∨
    (∃ t ds, pathObj environ env = .text t ∧ Parts t ds ∧ Each (InDirT x) ds l) ∨
    ∃ b ds, pathObj environ env = .bytes b ∧ Parts b ds ∧ Each (InDir x) ds l))
def FilesFail (environ : Option Txt) (env : Option Env) (x : Bs) (e : Exc) : Prop :=
  47 ∉ x ∧ ((BothPaths env ∧ e = .py (tx "ValueError") [.text (tx "env cannot contain 'PATH' and b'PATH' keys")]) ∨
    (¬BothPaths env ∧ ((∃ t a d b, pathObj environ env = .text t ∧ Parts t (a ++ d :: b) ∧ (∀ y ∈ a, ∃ z, encode y = .ok z) ∧ encode d = .error e) ∨
      (pathObj environ env ≠ .none ∧ (∀ t, pathObj environ env ≠ .text t) ∧ (∀ t, pathObj environ env ≠ .bytes t) ∧
        e = .py (tx "AttributeError") [.text (tx "'" ++ (pathObj environ env).ty ++ tx "' object has no attribute 'split'")]))))

/-- What `_fork_exec` gets. -/
structure Wanted (environ : Option Txt) (c : In) (args : List Obj) (exe : Obj) (r w : Int) (k : Fork) : Prop where
  args : k.args = args
  files : ∃ x, fsencode exe = .ok x ∧ Files environ c.env x k.exes
  env : EnvGives c.env k.env
  /-- `pass_fds` and the write end of the error pipe, each once, in order -/
  sorted : k.keep.Pairwise (· < ·)
  keep : ∀ fd, fd ∈ k.keep ↔ fd ∈ c.pass ∨ fd = w
  same : k.closeFds = c.closeFds ∧ k.cwd = c.cwd ∧ k.ends = c.ends ∧ k.errRead = r ∧ k.errWrite = w ∧ k.restore = c.restore ∧ k.session = c.session ∧
    k.group = c.group ∧ k.gid = c.gid ∧ k.gids = c.gids ∧ k.uid = c.uid ∧ k.umask = c.umask ∧ k.preexec = c.preexec
structure PlanLaw (f : Option Txt → In → List Obj → Obj → Int → Int → R Fork) : Prop where
  ok : ∀ p c l x r w k, f p c l x r w = .ok k → Wanted p c l x r w k
  fails : ∀ p c l x r w e, f p c l x r w = .error e ↔ EnvFails c.env e ∨ (∃ g, EnvGives c.env g) ∧
    (fsencode x = .error e ∨ ∃ b, fsencode x = .ok b ∧ FilesFail p c.env b e)

/-! ### Proofs -/

theorem envList_ok {env : Env} {l : List Bs} (h : envList env = .ok l) : Each Entry1 env l := by
  induction env generalizing l with
  | nil => cases h; exact .nil
  | cons p env ih =>
    obtain ⟨k, v⟩ := p
    unfold envList at h
    rcases hk : fsencode k with e | k' <;> rw [hk] at h
    · cases h
    dsimp only at h
    split at h
    · cases h
    rename_i hn
    rcases hv : fsencode v with e | v' <;> rw [hv] at h
    · cases h
    dsimp only at h
    rcases hr : envList env with e | r <;> rw [hr] at h
    · cases h
    cases h
    exact .cons ⟨k', v', hk, hn, hv, by simp⟩ (ih hr)
theorem envList_err {env : Env} {e : Exc} (h : envList env = .error e) : ∃ a p b, env = a ++ p :: b ∧ (∃ l, Each Entry1 a l) ∧ Refused p e := by
  induction env with
  | nil => cases h
  | cons p env ih =>
    obtain ⟨k, v⟩ := p
    unfold envList at h
    rcases hk : fsencode k with e' | k' <;> rw [hk] at h
    · cases h; exact ⟨[], _, env, rfl, ⟨[], .nil⟩, .inl hk⟩
    dsimp only at h
    split at h
    · rename_i hn; cases h; exact ⟨[], _, env, rfl, ⟨[], .nil⟩, .inr (.inl ⟨k', hk, hn, rfl⟩)⟩
    rename_i hn
    rcases hv : fsencode v with e' | v' <;> rw [hv] at h
    · cases h; exact ⟨[], _, env, rfl, ⟨[], .nil⟩, .inr (.inr ⟨k', hk, hn, hv⟩)⟩
    dsimp only at h
    rcases hr : envList env with e' | r <;> rw [hr] at h
    · cases h
      obtain ⟨a, p, b, rfl, ⟨l, hl⟩, hp⟩ := ih hr
      exact ⟨(k, v) :: a, p, b, rfl, ⟨_, .cons ⟨k', v', hk, hn, hv, rfl⟩ hl⟩, hp⟩
    · cases h
theorem entry_not {p s e} (h : Entry1 p s) (h' : Refused p e) : False := by
  obtain ⟨k, v, h1, h2, h3, _⟩ := h
  rcases h' with h' | ⟨k', h', h4, _⟩ | ⟨k', h', _, h4⟩
  · rw [h1] at h'; cases h'
  · rw [h1] at h'; cases h'; exact h2 h4
  · rw [h3] at h4; cases h4
theorem refused_one {p e e'} (h : Refused p e) (h' : Refused p e') : e = e' := by
  rcases h with h | ⟨k, h, h1, h2⟩ | ⟨k, h, h1, h2⟩ <;> rcases h' with h' | ⟨k', h', h1', h2'⟩ | ⟨k', h', h1', h2'⟩ <;> rw [h] at h' <;> cases h'
  · rfl
  · rw [h2, h2']
  · exact absurd h1 h1'
  · exact absurd h1' h1
  · rw [h2] at h2'; cases h2'; rfl
theorem each_not {a : Env} {p b l e} (h : Each Entry1 (a ++ p :: b) l) (h' : Refused p e) : False := by
  induction a generalizing l with
  | nil => cases h with | cons h _ => exact entry_not h h'
  | cons _ _ ih => cases h with | cons _ h => exact ih h
theorem first_one {a a' : Env} {p p' b b' l l' e e'} (h : a ++ p :: b = a' ++ p' :: b') (hl : Each Entry1 a l) (hl' : Each Entry1 a' l') (hp : Refused p e) (hp' : Refused p' e') : e = e' := by
  induction a generalizing a' l l' with
  | nil => cases a' with
    | nil => cases h; exact refused_one hp hp'
    | cons q a' => cases h; cases hl' with | cons h _ => exact (entry_not h hp).elim
  | cons q a ih => cases a' with
    | nil => cases h; cases hl with | cons h _ => exact (entry_not h hp').elim
    | cons q' a' =>
      injection h with h1 h2
      cases hl with | cons _ hl => cases hl' with | cons _ hl' => exact ih h2 hl hl'

/-- The environment part of the body -/
def envPart (env : Option Env) : R (Option (List Bs)) := match env with | none => .ok none | some env => (envList env).map some
theorem envPart_ok {env g} (h : envPart env = .ok g) : EnvGives env g := by
  cases env with
  | none => cases h; rfl
  | some env =>
    rcases hh : envList env with e | l <;> simp only [envPart, hh, Except.map] at h
    · cases h
    · cases h; exact ⟨l, rfl, envList_ok hh⟩
theorem envPart_err {env e} : envPart env = .error e ↔ EnvFails env e := by
  constructor
  · intro h
    cases env with
    | none => cases h
    | some env =>
      rcases hh : envList env with e' | l <;> simp only [envPart, hh, Except.map] at h
      · cases h
        obtain ⟨a, p, b, rfl, hl, hp⟩ := envList_err hh
        exact ⟨a, p, b, rfl, hl, hp⟩
      · cases h
  · rintro ⟨a, p, b, rfl, ⟨l, hl⟩, hp⟩
    rcases hh : envList (a ++ p :: b) with e' | m
    · obtain ⟨a', p', b', h1, ⟨l', hl'⟩, hp'⟩ := envList_err hh
      have := first_one h1 hl hl' hp hp'
      simp [envPart, hh, Except.map, this]
    · exact (each_not (envList_ok hh) hp).elim
theorem envGives_not {env g e} (h : EnvGives env g) (h' : EnvFails env e) : False := by
  obtain ⟨a, p, b, rfl, _, hp⟩ := h'
  obtain ⟨l, _, hl⟩ := h
  exact each_not hl hp

theorem split_ne (t : List Nat) : splitOn 58 t ≠ [] := by
  cases t with
  | nil => simp [splitOn]
  | cons c t => unfold splitOn; split; · simp
                split <;> simp
theorem split_parts (t : List Nat) : Parts t (splitOn 58 t) := by
  refine ⟨split_ne t, ?_, ?_⟩
  · induction t with
    | nil => simp [splitOn]
    | cons c t ih =>
      unfold splitOn; split
      · intro d hd; rcases List.mem_cons.1 hd with rfl | hd
        · simp
        · exact ih d hd
      · rename_i hc
        split
        · rename_i h; exact absurd h (split_ne t)
        · rename_i w r h
          rw [h] at ih
          intro d hd; rcases List.mem_cons.1 hd with rfl | hd
          · have := ih w (by simp); simp only [List.mem_cons, not_or]; exact ⟨fun h => hc h.symm, this⟩
          · exact ih d (by simp [hd])
  · induction t with
    | nil => rfl
    | cons c t ih =>
      unfold splitOn; split
      · rename_i hc
        rcases h : splitOn 58 t with _ | ⟨w, r⟩
        · exact absurd h (split_ne t)
        · rw [h] at ih; simp [join58, ih, hc]
      · split
        · rename_i h; exact absurd h (split_ne t)
        · rename_i w r h
          rw [h] at ih
          cases r with
          | nil => simp only [join58] at ih ⊢; rw [ih]
          | cons a r => simp only [join58, List.cons_append] at ih ⊢; rw [ih]
theorem parts_split {t l} (h : Parts t l) : l = splitOn 58 t := by
  obtain ⟨h1, h2, h3⟩ := h
  induction l generalizing t with
  | nil => exact absurd rfl h1
  | cons a l ih =>
    have ha : 58 ∉ a := h2 a (by simp)
    cases l with
    | nil =>
      simp only [join58] at h3; subst h3
      clear ih h1 h2
      induction a with
      | nil => rfl
      | cons c a ih =>
        simp only [List.mem_cons, not_or] at ha
        unfold splitOn; rw [if_neg (fun h => ha.1 h.symm), ← ih ha.2]
    | cons b l =>
      have := ih (t := join58 (b :: l)) (by simp) (fun d hd => h2 d (by simp [hd])) rfl
      simp only [join58] at h3; subst h3
      clear ih h1 h2
      induction a with
      | nil => simp only [List.nil_append]; unfold splitOn; rw [if_pos rfl, ← this]
      | cons c a ih =>
        simp only [List.mem_cons, not_or] at ha
        rw [List.cons_append]; unfold splitOn; rw [if_neg (fun h => ha.1 h.symm), ← ih ha.2]

theorem joinB_in {x : Bs} (hx : 47 ∉ x) (d : Bs) : InDir x d (joinB d x) := by
  have h0 : x.head? ≠ some 47 := by
    intro h; cases x with
    | nil => cases h
    | cons a x => simp at h; exact hx (by simp [h])
  unfold joinB InDir
  by_cases hd : d = []
  · left; simp [hd]
  · right
    have : d.isEmpty = false := by simpa using hd
    by_cases hl : d.getLast? = some 47
    · left; simp [h0, this, hl]
    · right; simp [h0, this, hl, hd]
theorem each_map {α β : Type} {e : α → β → Prop} {f : α → β} (h : ∀ a, e a (f a)) (l : List α) : Each e l (l.map f) := by
  induction l with | nil => exact .nil | cons a l ih => exact .cons (h a) ih
theorem mapM_ok {l : List Txt} {m : List Bs} (h : l.mapM encode = .ok m) {x} (hx : 47 ∉ x) : Each (InDirT x) l (m.map (joinB · x)) := by
  induction l generalizing m with
  | nil => cases h; exact .nil
  | cons a l ih =>
    rw [List.mapM_cons] at h
    rcases ha : encode a with e | b <;> rw [ha] at h
    · cases h
    rcases hl : l.mapM encode with e | r <;> rw [hl] at h
    · cases h
    cases h
    exact .cons ⟨b, ha, joinB_in hx b⟩ (ih hl)
theorem mapM_err {l : List Txt} {e} : l.mapM encode = .error e ↔ ∃ a d b, l = a ++ d :: b ∧ (∀ y ∈ a, ∃ z, encode y = .ok z) ∧ encode d = .error e := by
  induction l with
  | nil => constructor
           · intro h; cases h
           · rintro ⟨a, d, b, h, _⟩; simp at h
  | cons x l ih =>
    rw [List.mapM_cons]
    rcases hx : encode x with e' | z
    · constructor
      · intro h; cases h; exact ⟨[], x, l, rfl, by simp, hx⟩
      · rintro ⟨a, d, b, h, h1, h2⟩
        cases a with
        | nil => cases h; rw [hx] at h2; cases h2; rfl
        | cons y a => cases h; obtain ⟨z, hz⟩ := h1 x (by simp); rw [hx] at hz; cases hz
    · constructor
      · intro h
        rcases hl : l.mapM encode with e' | r <;> rw [hl] at h
        · cases h
          obtain ⟨a, d, b, rfl, h1, h2⟩ := ih.1 hl
          refine ⟨x :: a, d, b, rfl, ?_, h2⟩
          intro y hy; rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨z, hx⟩
          · exact h1 y hy
        · cases h
      · rintro ⟨a, d, b, h, h1, h2⟩
        cases a with
        | nil => cases h; rw [hx] at h2; cases h2
        | cons y a => cases h; rw [ih.2 ⟨a, d, b, rfl, fun y hy => h1 y (by simp [hy]), h2⟩]; rfl

theorem pathOf_eq (p : Option Txt) (env : Option Env) : (BothPaths env ∧ pathOf p env = .error (.py (tx "ValueError") [.text (tx "env cannot contain 'PATH' and b'PATH' keys")])) ∨
    (¬BothPaths env ∧ pathOf p env = pathOf.go (pathObj p env)) := by
  cases env with
  | none => right; constructor
            · rintro ⟨_, _, _, h, _⟩; cases h
            · cases p <;> rfl
  | some env =>
    simp only [pathOf, pathObj]
    rcases h1 : env.lookup (.text (tx "PATH")) with _ | o <;> rcases h2 : env.lookup (.bytes (tx "PATH")) with _ | b
    · right; refine ⟨?_, by simp only [h1, h2]⟩; rintro ⟨l, o, b, h, h3, _⟩; cases h; rw [h1] at h3; cases h3
    · right; refine ⟨?_, by simp [h1, h2]⟩; rintro ⟨l, o, b, h, h3, _⟩; cases h; rw [h1] at h3; cases h3
    · right
      refine ⟨?_, by simp only [h1, h2]; cases o <;> rfl⟩
      rintro ⟨l, o, b, h, _, _, h3⟩; cases h; rw [h2] at h3; cases h3
    · by_cases ho : o = .none
      · right; subst ho; refine ⟨?_, by simp [h1, h2]⟩; rintro ⟨l, o, b, h, h3, h4, _⟩; cases h; rw [h1] at h3; cases h3; exact h4 rfl
      · left; exact ⟨⟨env, o, b, rfl, h1, ho, h2⟩, by simp [h1, h2, ho]⟩

theorem files_ok {p env x m} (h : pathOf p env = .ok m) (hx : 47 ∉ x) : Files p env x (m.map (joinB · x)) := by
  right; refine ⟨hx, ?_⟩
  rcases pathOf_eq p env with ⟨_, h1⟩ | ⟨hb, h1⟩ <;> rw [h1] at h
  · cases h
  refine ⟨hb, ?_⟩
  rcases ho : pathObj p env with _ | _ | _ | t | b | _ | _ <;> rw [ho] at h
  case none =>
    left; refine ⟨rfl, ?_⟩
    have : m = [tx "/bin", tx "/usr/bin"] := by
      have h := Except.ok.inj h; rw [← h]; decide +kernel
    subst this
    have h0 : x.head? ≠ some 47 := by
      intro h; cases x with
      | nil => cases h
      | cons a x => simp at h; exact hx (by simp [h])
    simp [joinB, h0, tx]
  case text => right; left; exact ⟨t, _, rfl, split_parts t, mapM_ok h hx⟩
  case bytes => right; right; cases h; exact ⟨b, _, rfl, split_parts b, each_map (joinB_in hx) _⟩
  all_goals cases h
theorem files_err {p env x} (hx : 47 ∉ x) {e} : pathOf p env = .error e ↔ FilesFail p env x e := by
  unfold FilesFail
  rcases pathOf_eq p env with ⟨hb, h1⟩ | ⟨hb, h1⟩ <;> rw [h1]
  · simp only [Except.error.injEq, hb, hx, not_false_eq_true, true_and, not_true, false_and, or_false]; exact eq_comm
  simp only [hb, hx, not_false_eq_true, true_and, false_and, false_or]
  rcases ho : pathObj p env with _ | _ | _ | t | b | _ | _
  case none => constructor
               · intro h; cases h
               · rintro (⟨_, _, _, _, h, _⟩ | ⟨h, _⟩)
                 · cases h
                 · exact absurd rfl h
  case bytes => constructor
                · intro h; cases h
                · rintro (⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩)
                  · cases h
                  · exact absurd rfl (h b)
  case text =>
    simp only [pathOf.go, mapM_err]
    constructor
    · rintro ⟨a, d, b, h, h2, h3⟩; left; exact ⟨t, a, d, b, rfl, h ▸ split_parts t, h2, h3⟩
    · rintro (⟨t', a, d, b, h, h2, h3, h4⟩ | ⟨_, h, _⟩)
      · cases h; exact ⟨a, d, b, (parts_split h2).symm, h3, h4⟩
      · exact absurd rfl (h t)
  all_goals
    simp only [pathOf.go, Except.error.injEq]
    constructor
    · intro h; right; exact ⟨by simp, by simp, by simp, h.symm⟩
    · rintro (⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h⟩)
      · cases h
      · exact h.symm

theorem mem_insert (x y : Int) (l : List Int) : y ∈ insertFd x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertFd]
  | cons z l ih =>
    unfold insertFd; split
    · simp
    · split
      · rename_i h; subst h; simp
      · simp only [List.mem_cons, ih]; constructor
        · rintro (h | h | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]
theorem insert_sorted (x : Int) {l : List Int} (h : l.Pairwise (· < ·)) : (insertFd x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertFd]
  | cons z l ih =>
    have h0 := List.pairwise_cons.1 h
    unfold insertFd; split
    · rename_i hx
      refine List.pairwise_cons.2 ⟨?_, h⟩
      intro a ha; rcases List.mem_cons.1 ha with rfl | ha
      · exact hx
      · exact Int.lt_trans hx (h0.1 a ha)
    · split
      · exact h
      · refine List.pairwise_cons.2 ⟨?_, ih h0.2⟩
        intro a ha; rcases (mem_insert x a l).1 ha with rfl | ha
        · omega
        · exact h0.1 a ha
theorem keep_law (l : List Int) : (l.foldr insertFd []).Pairwise (· < ·) ∧ ∀ y, y ∈ l.foldr insertFd [] ↔ y ∈ l := by
  induction l with
  | nil => simp
  | cons x l ih => exact ⟨insert_sorted x ih.1, fun y => by rw [List.foldr_cons, mem_insert, ih.2, List.mem_cons]⟩

theorem plan_eq (p : Option Txt) (c : In) (l : List Obj) (x : Obj) (r w : Int) : plan p c l x r w = match envPart c.env with
    | .error e => .error e
    | .ok env => match fsencode x with
      | .error e => .error e
      | .ok x => match (if !(dirnameL x).isEmpty then .ok [x] else (pathOf p c.env).map (·.map (joinB · x)) : R (List Bs)) with
        | .error e => .error e
        | .ok exes => .ok ⟨l, exes, c.closeFds, (w :: c.pass).foldr insertFd [], c.cwd, env, c.ends, r, w, c.restore, c.session, c.group, c.gid, c.gids, c.uid, c.umask, c.preexec⟩ := by
  unfold plan envPart; cases c.env <;> rfl
theorem plan_law : PlanLaw plan := by
  constructor
  · intro p c l x r w k h
    rw [plan_eq] at h
    rcases he : envPart c.env with e | g <;> rw [he] at h
    · cases h
    rcases hx : fsencode x with e | b <;> rw [hx] at h
    · cases h
    dsimp only at h
    have hk := keep_law (w :: c.pass)
    have fin : ∀ exes, Files p c.env b exes → k = ⟨l, exes, c.closeFds, (w :: c.pass).foldr insertFd [], c.cwd, g, c.ends, r, w, c.restore, c.session, c.group, c.gid, c.gids, c.uid, c.umask, c.preexec⟩ → Wanted p c l x r w k := by
      rintro exes hf rfl
      exact ⟨rfl, ⟨b, hx, hf⟩, envPart_ok he, hk.1, fun fd => by rw [hk.2, List.mem_cons, or_comm], by simp⟩
    by_cases hs : 47 ∈ b
    · have hd : (dirnameL b).isEmpty = false := by
        rcases hh : (dirnameL b).isEmpty
        · rfl
        · exact absurd hs ((dirname_nil b).1 hh)
      rw [hd] at h; exact fin _ (.inl ⟨hs, rfl⟩) (Except.ok.inj h).symm
    · rw [(dirname_nil b).2 hs] at h
      rcases hp : pathOf p c.env with e | m <;> rw [hp] at h
      · cases h
      exact fin _ (files_ok hp hs) (Except.ok.inj h).symm
  · intro p c l x r w e
    rw [plan_eq]
    rcases he : envPart c.env with e' | g
    · have h1 := envPart_err.1 he
      constructor
      · intro h; cases h; exact .inl h1
      · rintro (h | ⟨⟨g, hg⟩, _⟩)
        · rw [← envPart_err, he] at h; cases h; rfl
        · exact (envGives_not hg h1).elim
    have h1 := envPart_ok he
    have h2 : ¬EnvFails c.env e := fun h => envGives_not h1 h
    have h3 : ∃ g, EnvGives c.env g := ⟨g, h1⟩
    simp only [h2, h3, false_or, true_and]
    rcases hx : fsencode x with e' | b
    · simp
    simp only [reduceCtorEq, false_or, Except.ok.injEq, exists_eq_left']
    by_cases hs : 47 ∈ b
    · have hd : (dirnameL b).isEmpty = false := by
        rcases hh : (dirnameL b).isEmpty
        · rfl
        · exact absurd hs ((dirname_nil b).1 hh)
      rw [hd]; constructor
      · intro h; cases h
      · intro h; exact absurd hs h.1
    · rw [(dirname_nil b).2 hs, ← files_err hs]
      rcases hp : pathOf p c.env with e' | m
      · simp [Except.map]
      · simp [Except.map]
end PyLean.CoreLibs.SubprocMod.Exec
