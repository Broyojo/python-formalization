import PyLean.CoreLibs.SubprocMod.ExecWays

/-! Wrong versions of `Popen._execute_child`, each refused by the law. -/

namespace PyLean.CoreLibs.SubprocMod.Exec

theorem files_fun {p env x l m} (h : Files p env x l) (hp : pathOf p env = .ok m) (hx : 47 ∉ x) : l = m.map (joinB · x) := by
  have key : ∀ d y, InDir x d y → y = joinB d x := by
    intro d y hy
    have := joinB_in hx d
    unfold InDir at hy this
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> rcases this with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2, g3⟩ <;> simp_all
  have map : ∀ {l m}, Each (InDir x) l m → m = l.map (joinB · x) := by
    intro l m h; induction h with | nil => rfl | cons h _ ih => rw [key _ _ h, ih]; rfl
  have mapT : ∀ {l m n}, Each (InDirT x) l m → l.mapM encode = .ok n → m = n.map (joinB · x) := by
    intro l m n h; induction h generalizing n with
    | nil => intro h; cases h; rfl
    | @cons a b l m h _ ih =>
      intro hn
      obtain ⟨z, h1, h2⟩ := h
      rw [List.mapM_cons, h1] at hn
      rcases hl : l.mapM encode with e | r <;> rw [hl] at hn
      · cases hn
      · cases hn; rw [key _ _ h2, ih hl]; rfl
  rcases h with ⟨h, _⟩ | ⟨_, hb, h⟩
  · exact absurd h hx
  rcases pathOf_eq p env with ⟨h1, _⟩ | ⟨_, h1⟩
  · exact absurd h1 hb
  rw [h1] at hp
  rcases h with ⟨ho, _⟩ | ⟨t, ds, ho, h2, h3⟩ | ⟨t, ds, ho, h2, h3⟩ <;> rw [ho] at hp
  · have := files_ok (p := p) (env := env) (x := x) (m := m) (by rw [h1, ho]; exact hp) hx
    rcases this with ⟨h, _⟩ | ⟨_, _, h⟩
    · exact absurd h hx
    · rcases h with ⟨_, h⟩ | ⟨t, _, h, _⟩ | ⟨t, _, h, _⟩
      · rw [h]; assumption
      · rw [ho] at h; cases h
      · rw [ho] at h; cases h
  · rw [parts_split h2] at h3; exact mapT h3 hp
  · cases hp; rw [parts_split h2] at h3; exact map h3

instance {α : Type} [DecidableEq α] : DecidableEq (R α)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)
def isOk {α : Type} : R α → Bool | .ok _ => true | .error _ => false

/-- With a shell `args[0]` stays `/bin/sh`. -/
def wShell (a : Bool) (c : In) : R (List Obj × Obj) := (prep a c).map fun p => if c.shell.truth then (p.1.set 0 (shOf a), p.2) else p
theorem wShell_no : ¬ArgsLaw wShell := fun h => absurd (h.shellGiven false { args := .obj (.text [120]), shell := .bool true, executable := .text [121] } [.text [120]] rfl rfl
  (.inl ⟨_, rfl, rfl⟩)) (by decide +kernel)
/-- The program is always the first item. -/
def wExe (a : Bool) (c : In) : R (List Obj × Obj) := prep a { c with executable := .none }
theorem wExe_no : ¬ArgsLaw wExe := fun h => absurd (h.given false { args := .seq [.text [120]] none, executable := .text [121] } [.text [120]] rfl (by decide)
  (.inr (.inr (.inr rfl)))) (by decide +kernel)
/-- posix_spawn although descriptors are to be passed on -/
def wPass (p q : Bool) (c : In) (x : Obj) : R Bool := canSpawn p q { c with pass := [] } x
theorem wPass_no : ¬SpawnLaw wPass := fun h => by
  have := ((h.yes true true { args := .seq [] none, pass := [7] } (.text [47])).1 (by decide +kernel)).2.2.1.pass
  exact absurd this (by decide)
/-- posix_spawn for a name that is still to be looked up in PATH -/
def wBare (p q : Bool) (c : In) (_ : Obj) : R Bool := canSpawn p q c (.text [47])
theorem wBare_no : ¬SpawnLaw wBare := fun h => by
  obtain ⟨p, h1, h2⟩ := ((h.yes true true { args := .seq [] none } (.text [120])).1 (by decide +kernel)).2.1
  rcases h1 with h1 | h1 <;> cases h1
  exact absurd h2 (by decide)

/-- Only an int or a bool can be under 0: `umask=-1.0` is refused. -/
def wInt (p q : Bool) (c : In) (x : Obj) : R Bool := canSpawn p q { c with umask := match c.umask with | .other i t b _ => .other i t b .none | o => o } x
theorem wInt_no : ¬SpawnLaw wInt := fun h => by
  have := (h.yes true true { args := .seq [] none, umask := .other 1 (tx "float") true (.answer true) } (.text [47])).2
    ⟨rfl, ((spawn_law.yes true true { args := .seq [] none } (.text [47])).1 (by decide +kernel)).2.1, ⟨rfl, fun _ => rfl, rfl, rfl, .inl rfl, .inl rfl, .inl rfl, rfl, rfl, rfl, rfl, rfl⟩, .inr ⟨_, _, _, rfl⟩⟩
  exact absurd this (by decide +kernel)

abbrev PlanFn := Option Txt → In → List Obj → Obj → Int → Int → R Fork
/-- The search path is that of the parent, also with `env`. -/
def wEnviron : PlanFn := fun p c l x r w => match plan p c l x r w, plan p { c with env := none } l x r w with
  | .ok k, .ok k' => .ok { k with exes := k'.exes }
  | .ok _, .error e => .error e
  | .error e, _ => .error e
/-- The write end of the error pipe is not kept open. -/
def wKeep : PlanFn := fun p c l x r w => (plan p c l x r w).map fun k => { k with keep := c.pass.foldr insertFd [] }
/-- `=` in a name is not looked for: the pair is left as it is. -/
def wEq : PlanFn := fun p c l x r w => plan p { c with env := c.env.map (·.filter fun q => match q.1 with | .text t => !t.contains 61 | _ => true) } l x r w
theorem wEnviron_no : ¬PlanLaw wEnviron := fun h => by
  let c : In := { args := .seq [] none, env := some [(.text (tx "PATH"), .text (tx "/a"))] }
  let k : Fork := ⟨[], [tx "/b/x"], c.closeFds, [6], c.cwd, some [tx "PATH=/a"], c.ends, 5, 6, c.restore, c.session, c.group, c.gid, c.gids, c.uid, c.umask, c.preexec⟩
  obtain ⟨x, h1, h2⟩ := (h.ok (some (tx "/b")) c [] (.text [120]) 5 6 k (by decide +kernel)).files
  have : x = [120] := by
    have h0 : fsencode (.text [120]) = .ok [120] := by decide +kernel
    rw [h0] at h1; exact (Except.ok.inj h1).symm
  subst this
  have := files_fun h2 (m := [tx "/a"]) (by decide +kernel) (by decide)
  exact absurd this (by decide +kernel)
theorem wKeep_no : ¬PlanLaw wKeep := fun h => by
  let c : In := { args := .seq [] none }
  let k : Fork := ⟨[], [tx "/x"], c.closeFds, [], c.cwd, none, c.ends, 5, 6, c.restore, c.session, c.group, c.gid, c.gids, c.uid, c.umask, c.preexec⟩
  have := ((h.ok none c [] (.text (tx "/x")) 5 6 k (by decide +kernel)).keep 6).2 (.inr rfl)
  exact absurd this (by decide)
theorem wEq_no : ¬PlanLaw wEq := fun h => by
  let c : In := { args := .seq [] none, env := some [(.text [61], .text [])] }
  have := (h.fails none c [] (.text (tx "/x")) 5 6 (.py (tx "ValueError") [.text (tx "illegal environment variable name")])).2
    (.inl ⟨[], _, [], rfl, ⟨[], .nil⟩, .inr (.inl ⟨[61], by decide +kernel, by decide, rfl⟩)⟩)
  have := congrArg isOk this
  exact absurd this (by decide +kernel)

def cls0 (n : Txt) : Builtin := if n = tx "OSError" then .cls true else .missing
def err0 (n : Int) : R Txt := .ok [n.natAbs]
abbrev ChildFn := (Txt → Builtin) → (Int → R Txt) → Bs → Obj → Obj → Exc
/-- A failed `chdir` is blamed on the program. -/
def wChdir : ChildFn := fun b st d _ exe => childExc b st d exe exe
/-- The errno is read as a decimal number, as far as it goes. -/
def wDec : ChildFn := fun b st d cwd exe => match split3 d with
  | some (n, h, m) => if h = tx "10" then childExc b st (n ++ 58 :: (tx "a" ++ 58 :: m)) cwd exe else childExc b st d cwd exe
  | none => childExc b st d cwd exe
/-- The text of the child is the text of the OSError. -/
def wText : ChildFn := fun b _ d cwd exe => childExc b (fun _ => .ok ((split3 d).map (·.2.2) |>.getD [])) d cwd exe
theorem wChdir_no : ¬ChildLaw wChdir := fun h => absurd (h.os cls0 err0 (tx "OSError:2:noexec:chdir") (tx "OSError") (tx "2") (tx "noexec:chdir") (tx "noexec:chdir") (.text [99]) (.text [120]) 2 [2]
  (by unfold Says; decide +kernel) (by decide +kernel) (by unfold Ascii; decide +kernel) (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel))) (by decide +kernel)
theorem wDec_no : ¬ChildLaw wDec := fun h => absurd (h.os cls0 err0 (tx "OSError:10:") (tx "OSError") (tx "10") [] [] .none (.text [120]) 16 [16]
  (by unfold Says; decide +kernel) (by decide +kernel) (by unfold Ascii; decide +kernel) (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel))) (by decide +kernel)
theorem wText_no : ¬ChildLaw wText := fun h => absurd (h.os cls0 err0 (tx "OSError:2:") (tx "OSError") (tx "2") [] [] .none (.text [120]) 2 [2]
  (by unfold Says; decide +kernel) (by decide +kernel) (by unfold Ascii; decide +kernel) (by decide +kernel) (by decide +kernel) (.inl (by decide +kernel))) (by decide +kernel)

/-! An outside that logs its calls and answers the reads from a list. -/

abbrev Wd := List Bs × List Int
def sys0 : Sys Wd where
  posixSpawn := false
  closeFrom := true
  android := false
  environPath := none
  builtin := cls0
  strerror := err0
  audit _ _ _ _ s := (.ok (), s)
  spawn _ s := ((none, .ok ()), s)
  pipe s := (.ok (5, 6), s)
  dup x s := (.ok (x + 1), s)
  close x s := (.ok (), s.1, x :: s.2)
  fork _ s := (.ok 77, s.1, 100 :: s.2)
  closeEnds _ s := (.ok (), s.1, 200 :: s.2)
  read _ _ s := match s.1 with | [] => (.ok [], s) | p :: l => (.ok p, l, s.2)
  waitpid x s := (.ok (x, 3), s.1, 300 :: s.2)
  exitcode x := x
def in0 : In := { args := .obj (.text (tx "/x")) }
def st0 (l : List Bs) : St Wd := ⟨none, false, none, (l, [])⟩
abbrev WayFn := {σ : Type} → Sys σ → In → St σ → R Unit × St σ
/-- The child that has failed is not waited for. -/
def wNoWait : WayFn := fun S c s => executeChild { S with waitpid := fun _ s => (.error (.ext 0 true), s) } c s
/-- The descriptors of the pipe stay open. -/
def wOpen : WayFn := fun S c s => executeChild { S with close := fun _ s => (.ok (), s) } c s
/-- The ends of the child are closed before the fork. -/
def wEarly : WayFn := fun S c s => executeChild { S with fork := fun k s => match S.closeEnds c.ends s with | (.ok _, s) => S.fork k s | (.error e, s) => (.error e, s)
                                                         closeEnds := fun _ s => (.ok (), s) } c s
theorem heard0 : Heard sys0 in0 (st0 [tx "OSError:2:"]) (.text (tx "/x")) (tx "OSError:2:") ⟨some 77, true, none, ([], [5, 200, 6, 100])⟩ :=
  ⟨5, 6, ⟨some 77, true, none, ([tx "OSError:2:"], [100])⟩, ⟨some 77, true, none, ([tx "OSError:2:"], [6, 100])⟩, ⟨some 77, true, none, ([tx "OSError:2:"], [200, 6, 100])⟩,
    ⟨some 77, true, none, ([], [200, 6, 100])⟩,
    ⟨[.text (tx "/x")], st0 [tx "OSError:2:"], ⟨[.text (tx "/x")], [tx "/x"], .bool true, [6], .none, none, in0.ends, 5, 6, .bool true, .bool false, .int (-1), .none, .none, .none, .int (-1), .none⟩, 77,
      ⟨none, false, none, ([tx "OSError:2:"], [100])⟩,
      ⟨st0 [tx "OSError:2:"], st0 [tx "OSError:2:"], 6, st0 [tx "OSError:2:"], [], by decide +kernel, rfl, by decide +kernel, rfl, .done (by decide), by decide, .done⟩, by decide +kernel, rfl, rfl⟩,
    rfl, rfl, .more (p := tx "OSError:2:") rfl (by decide) (by decide +kernel) (.last (p := []) rfl (.inl rfl)), rfl⟩
/-- The outcome in it: the log and `returncode` -/
def seen (f : WayFn) : List Int × Option Int := let r := f sys0 in0 (st0 [tx "OSError:2:"]); (r.2.out.2, r.2.returncode)
theorem law_seen {f : WayFn} (h : WaysLaw @f) : seen f = ([300, 5, 200, 6, 100], some 3) := by
  have := h.bad sys0 in0 _ _ _ _ 77 3 ⟨some 77, true, none, ([], [300, 5, 200, 6, 100])⟩ heard0 (by decide) rfl
  exact congrArg (fun r : R Unit × St Wd => (r.2.out.2, r.2.returncode)) this
theorem wNoWait_no : ¬WaysLaw @wNoWait := fun h => absurd (law_seen (f := @wNoWait) h) (by decide +kernel)
theorem wOpen_no : ¬WaysLaw @wOpen := fun h => absurd (law_seen (f := @wOpen) h) (by decide +kernel)
theorem wEarly_no : ¬WaysLaw @wEarly := fun h => absurd (law_seen (f := @wEarly) h) (by decide +kernel)

/-- The repr of all the bytes is made, then cut. -/
def wRepr (b : Txt → Builtin) (st : Int → R Txt) (d : Bs) (cwd exe : Obj) : Exc := match childExc b st d cwd exe with
  | .py c [.text t] => if (tx "invalid literal for int()").isPrefixOf t then .py c [.text (tx "invalid literal for int() with base 16: " ++ (reprB ((d.drop 8).takeWhile (· ≠ 58))).take 200)] else .py c [.text t]
  | e => e
theorem wRepr_no : ¬ChildLaw wRepr := fun h => absurd (h.noInt cls0 err0 (tx "OSError:" ++ (List.replicate 200 122 ++ [39] ++ tx ":")) (tx "OSError") (List.replicate 200 122 ++ [39]) [] [] .none .none
  (by unfold Says; decide +kernel) (by decide +kernel) (by unfold Ascii; decide +kernel) rfl (by decide +kernel) (by decide +kernel)) (by decide +kernel)

def ExecWrong : Prop := ¬ArgsLaw wShell ∧ ¬ArgsLaw wExe ∧ ¬SpawnLaw wPass ∧ ¬SpawnLaw wBare ∧ ¬SpawnLaw wInt ∧ ¬PlanLaw wEnviron ∧ ¬PlanLaw wKeep ∧ ¬PlanLaw wEq ∧
  ¬ChildLaw wChdir ∧ ¬ChildLaw wDec ∧ ¬ChildLaw wText ∧ ¬ChildLaw wRepr ∧ ¬WaysLaw @wNoWait ∧ ¬WaysLaw @wOpen ∧ ¬WaysLaw @wEarly
theorem execWrong_proven : ExecWrong := ⟨wShell_no, wExe_no, wPass_no, wBare_no, wInt_no, wEnviron_no, wKeep_no, wEq_no, wChdir_no, wDec_no, wText_no, wRepr_no, wNoWait_no, wOpen_no, wEarly_no⟩
end PyLean.CoreLibs.SubprocMod.Exec
