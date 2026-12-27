import PyLean.TextLibs.Sh.TreeSpec
import PyLean.TextLibs.Sh.Laws

/-! `rmtree` with file descriptors removes nothing outside of its tree. -/

namespace PyLean.TextLibs.Sh

open PyLean
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_ok tries_error tries_congr cs)

section
variable {U O α β γ C : Type}

theorem each_inv {body : β → γ → M U O β} {h : O → U → Prop} {k : β → U → Prop} (I : U → Prop) (P : γ → Prop) (H : ∀ b x s (k : β → U → Prop), P x → I s → (∀ b s, I s → k b s) → Tries (body b x s) k h) : ∀ l b s, (∀ x ∈ l, P x) → I s →
    (∀ b s, I s → k b s) → Tries (eachX body l b s) k h
  | [], b, s, _, hi, K => by unfold eachX; rw [tries_pure]; exact K b s hi
  | x :: r, b, s, hp, hi, K => by
    unfold eachX; rw [tries_bind]
    exact H b x s _ (hp x List.mem_cons_self) hi fun b s hi => each_inv I P H r b s (fun y hy => hp y (List.mem_cons_of_mem _ hy)) hi K
theorem while_inv {W : World U O} {body : β → M U O (β ⊕ γ)} {h : O → U → Prop} {k : γ → U → Prop} (I : U → Prop) (hout : ∀ s, I s → h W.out s) (H : ∀ b s (k : β ⊕ γ → U → Prop), I s → (∀ x s, I s → k x s) → Tries (body b s) k h) : ∀ n b s, I s →
    (∀ c s, I s → k c s) → Tries (whileX W body n b s) k h
  | 0, b, s, hi, _ => by unfold whileX; rw [tries_raise]; exact hout s hi
  | n + 1, b, s, hi, K => by
    unfold whileX; rw [tries_bind]
    refine H b s _ hi fun x s hi => ?_
    cases x with
    | inl b => exact while_inv I hout H n b s hi K
    | inr c => rw [tries_pure]; exact K c s hi
theorem with_call (W : World U O) (n : String) (a : List O) : (W.with C).call n a = low (W.call n a) := rfl
theorem with_attr (W : World U O) (n : String) (a : O) : (W.with C).attr n a = low (W.attr n a) := rfl
theorem with_setattr (W : World U O) (n : String) (a b : O) : (W.with C).setattr n a b = low (W.setattr n a b) := rfl
theorem with_truth (W : World U O) (a : O) : (W.with C).truth a = low (W.truth a) := rfl
theorem with_items (W : World U O) (a : O) : (W.with C).items a = low (W.items a) := rfl

/-- The step gave `x`, at some time; the truth of `x` was found -/
def Gave (W : World U O) (n : String) (a : List O) (x : O) : Prop := ∃ s s', W.call n a s = (.ok x, s')
def Said (W : World U O) (x : O) : Prop := ∃ s s', W.truth x s = (.ok true, s')
/-- A file system with a tree at `path`, seen from the descriptor `fd`. `Own d`: `d` stands for a directory of the tree. `Safe`: everything outside of the tree is as it was. Only `os.unlink` and `os.rmdir` can break that, and they do
not for a name in a directory of the tree, nor for the tree itself. A directory that was opened from one of the tree, or as the tree itself, is one of the tree if it is the file that `stat` had seen before. -/
structure InTree (W : World U O) (path fd : O) (Own : O → Prop) (Safe : U → Prop) : Prop where
  call : ∀ n a s, n ≠ "os.unlink(_, dir_fd=_)" → n ≠ "os.rmdir(_, dir_fd=_)" → Safe s → Safe (W.call n a s).2
  attr : ∀ n a s, Safe s → Safe (W.attr n a s).2
  setattr : ∀ n a b s, Safe s → Safe (W.setattr n a b s).2
  truth : ∀ a s, Safe s → Safe (W.truth a s).2
  items : ∀ a s, Safe s → Safe (W.items a s).2
  unlink : ∀ name d s, Own d → Safe s → Safe (W.call "os.unlink(_, dir_fd=_)" [name, d] s).2
  rmdir : ∀ name d s, (Own d ∨ (name = path ∧ d = fd)) → Safe s → Safe (W.call "os.rmdir(_, dir_fd=_)" [name, d] s).2
  same : ∀ name d st x y z, (Own d ∧ ∃ e, Gave W "_.stat(follow_symlinks=_)" [e, W.bool false] st) ∨ (name = path ∧ d = fd ∧ Gave W "os.lstat(_, dir_fd=_)" [name, d] st) →
    Gave W "os.open(_, _, dir_fd=_)" [name, W.glob "os.O_RDONLY | os.O_NONBLOCK", d] x → Gave W "os.fstat(_)" [x] y → Gave W "os.path.samestat(_, _)" [st, y] z → Said W z → Own x

variable {W : World U O} {path fd : O} {Own : O → Prop} {Safe : U → Prop}
/-- What holds of an item of the stack: a directory other than the first is examined and removed from a directory of the tree. -/
def JobOk (path fd : O) (Own : O → Prop) (j : Job O) : Prop := j.func = .close ∨ (j.entry = none ∧ j.path = path ∧ j.fd = fd) ∨ ((∃ e, j.entry = some e) ∧ Own j.fd)
def Inv (path fd : O) (Own : O → Prop) (Safe : U → Prop) (s : U × Keep O) : Prop := Safe s.1 ∧ ∀ j ∈ s.2.1, JobOk path fd Own j
abbrev Kept (I : U × Keep O → Prop) (m : M (U × Keep O) O α) (s : U × Keep O) : Prop := ∀ (k : α → U × Keep O → Prop) (h : O → U × Keep O → Prop), I s → (∀ a s, I s → k a s) → (∀ e s, I s → h e s) → Tries (m s) k h

theorem inv_push {j : Job O} {u : U} {l : List (Job O)} {f : String} (h : Inv path fd Own Safe (u, l, f)) (hj : JobOk path fd Own j) : Inv path fd Own Safe (u, j :: l, f) :=
  ⟨h.1, fun i hi => (List.mem_cons.1 hi).elim (fun e => e ▸ hj) (h.2 i)⟩
theorem exc2 {c d : String} {e : O} {a b r : Prop} (ha : a) (hb : b) (hr : r) : if W.isExc c e = true then a else if W.isExc d e = true then b else r := by
  split
  · exact ha
  · split
    · exact hb
    · exact hr
theorem unlink_safe (T : InTree W path fd Own Safe) (onexc topfd p : O) (ht : Own topfd) (u : Unit) (e : O) (s : U × Keep O) : Kept (Inv path fd Own Safe) (unlinkPass W onexc topfd p u e) s := by
  intro k h hi K H
  have C {n : String} {a : List O} {s : U × Keep O} {k : O → U → Prop} {h : O → U → Prop} (h1 : n ≠ "os.unlink(_, dir_fd=_)") (h2 : n ≠ "os.rmdir(_, dir_fd=_)") (hi : Inv path fd Own Safe s) (K : ∀ x u, Inv path fd Own Safe (u, s.2) → k x u)
      (H : ∀ x u, Inv path fd Own Safe (u, s.2) → h x u) : Tries (W.call n a s.1) k h :=
    tries_of (fun x s' e => K x s' ⟨by have := T.call n a s.1 h1 h2 hi.1; rwa [e] at this, hi.2⟩) fun x s' e => H x s' ⟨by have := T.call n a s.1 h1 h2 hi.1; rwa [e] at this, hi.2⟩
  have A {n : String} {a : O} {s : U × Keep O} {k : O → U → Prop} {h : O → U → Prop} (hi : Inv path fd Own Safe s) (K : ∀ x u, Inv path fd Own Safe (u, s.2) → k x u) (H : ∀ x u, Inv path fd Own Safe (u, s.2) → h x u) : Tries (W.attr n a s.1) k h :=
    tries_of (fun x s' e => K x s' ⟨by have := T.attr n a s.1 hi.1; rwa [e] at this, hi.2⟩) fun x s' e => H x s' ⟨by have := T.attr n a s.1 hi.1; rwa [e] at this, hi.2⟩
  have B {a : O} {s : U × Keep O} {k : Bool → U → Prop} {h : O → U → Prop} (hi : Inv path fd Own Safe s) (K : ∀ x u, Inv path fd Own Safe (u, s.2) → k x u) (H : ∀ x u, Inv path fd Own Safe (u, s.2) → h x u) : Tries (W.truth a s.1) k h :=
    tries_of (fun x s' e => K x s' ⟨by have := T.truth a s.1 hi.1; rwa [e] at this, hi.2⟩) fun x s' e => H x s' ⟨by have := T.truth a s.1 hi.1; rwa [e] at this, hi.2⟩
  rw [← unlink_is]; unfold UnlinkStep; pushV [with_call, with_attr, with_truth, tries_low]
  refine A hi (fun n u hi => C (s := (u, s.2)) (by decide) (by decide) hi (fun full u hi => ?_) fun e u hi => H _ _ hi) fun e u hi => H _ _ hi
  have hh (e' : O) (u : U) (hi : Inv path fd Own Safe (u, s.2)) : (if W.isExc "FileNotFoundError" e' = true then k () (u, s.2) else if W.isExc "OSError" e' = true then
      Tries (W.call "_(_, _, _, direntry=_, dir_fd=_)" [onexc, W.glob "os.unlink", full, e', e, topfd] u) (fun _ u => k () (u, s.2)) fun e u => h e (u, s.2) else h e' (u, s.2)) := by
    split
    · exact K _ _ hi
    · split
      · exact C (s := (u, s.2)) (by decide) (by decide) hi (fun _ _ hi => K _ _ hi) fun _ _ hi => H _ _ hi
      · exact H _ _ hi
  have ul (u : U) (hi : Inv path fd Own Safe (u, s.2)) := A (s := (u, s.2)) (n := "name") (a := e) (k := fun n u => Tries (W.call "os.unlink(_, dir_fd=_)" [n, topfd] u) (fun _ u => k () (u, s.2)) fun e' u =>
      if W.isExc "FileNotFoundError" e' = true then k () (u, s.2) else if W.isExc "OSError" e' = true then
      Tries (W.call "_(_, _, _, direntry=_, dir_fd=_)" [onexc, W.glob "os.unlink", full, e', e, topfd] u) (fun _ u => k () (u, s.2)) fun e u => h e (u, s.2) else h e' (u, s.2)) hi
    (fun n u hi => tries_of (fun x s' e => K _ _ ⟨by have := T.unlink n topfd u ht hi.1; rwa [e] at this, hi.2⟩) fun x s' e => hh _ _ ⟨by have := T.unlink n topfd u ht hi.1; rwa [e] at this, hi.2⟩) hh
  refine C (s := (u, s.2)) (by decide) (by decide) hi (fun x u hi => B (s := (u, s.2)) hi (fun b u hi => ?_) fun e' u hi => exc2 (K _ _ hi) (ul u hi) (H _ _ hi)) fun e' u hi => exc2 (K _ _ hi) (ul u hi) (H _ _ hi)
  split
  · refine K _ _ ⟨hi.1, fun j hj => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact .inr (.inr ⟨⟨e, rfl⟩, ht⟩)
    · exact hi.2 j hj
  · exact ul u hi

theorem open_safe (T : InTree W path fd Own Safe) (onexc name : O) (j : Job O) (hj : (j.entry = none ∧ name = path ∧ j.path = path ∧ j.fd = fd) ∨ ((∃ e, j.entry = some e) ∧ Own j.fd)) (s : U × Keep O) :
    Kept (Inv path fd Own Safe) (openDir W onexc name j) s := by
  intro k h hi K H
  have C {n : String} {a : List O} {s : U × Keep O} {k : O → U → Prop} {h : O → U → Prop} (h1 : n ≠ "os.unlink(_, dir_fd=_)") (h2 : n ≠ "os.rmdir(_, dir_fd=_)") (hi : Inv path fd Own Safe s) (K : ∀ x u, Gave W n a x → Inv path fd Own Safe (u, s.2) → k x u)
      (H : ∀ x u, Inv path fd Own Safe (u, s.2) → h x u) : Tries (W.call n a s.1) k h :=
    tries_of (fun x s' e => K x s' ⟨_, _, e⟩ ⟨by have := T.call n a s.1 h1 h2 hi.1; rwa [e] at this, hi.2⟩) fun x s' e => H x s' ⟨by have := T.call n a s.1 h1 h2 hi.1; rwa [e] at this, hi.2⟩
  have B {a : O} {s : U × Keep O} {k : Bool → U → Prop} {h : O → U → Prop} (hi : Inv path fd Own Safe s) (K : ∀ x u, (x = true → Said W a) → Inv path fd Own Safe (u, s.2) → k x u) (H : ∀ x u, Inv path fd Own Safe (u, s.2) → h x u) : Tries (W.truth a s.1) k h :=
    tries_of (fun x s' e => K x s' (fun hx => ⟨_, _, hx ▸ e⟩) ⟨by have := T.truth a s.1 hi.1; rwa [e] at this, hi.2⟩) fun x s' e => H x s' ⟨by have := T.truth a s.1 hi.1; rwa [e] at this, hi.2⟩
  have I {a : O} {s : U × Keep O} {k : List O → U → Prop} {h : O → U → Prop} (hi : Inv path fd Own Safe s) (K : ∀ x u, Inv path fd Own Safe (u, s.2) → k x u) (H : ∀ x u, Inv path fd Own Safe (u, s.2) → h x u) : Tries (W.items a s.1) k h :=
    tries_of (fun x s' e => K x s' ⟨by have := T.items a s.1 hi.1; rwa [e] at this, hi.2⟩) fun x s' e => H x s' ⟨by have := T.items a s.1 hi.1; rwa [e] at this, hi.2⟩
  have go (st : O) (hst : (Own j.fd ∧ ∃ e, Gave W "_.stat(follow_symlinks=_)" [e, W.bool false] st) ∨ (name = path ∧ j.fd = fd ∧ Gave W "os.lstat(_, dir_fd=_)" [name, j.fd] st)) (u : U) (hi : Inv path fd Own Safe (u, s.2)) :
      Tries (openRest W onexc name j st (u, s.2)) k h := by
    unfold openRest
    pushV [with_call, with_truth, with_items, tries_low, tries_push, tries_now]
    have hi' (f : String) (u : U) (hi : Inv path fd Own Safe (u, s.2)) : Inv path fd Own Safe (u, s.2.1, f) := hi
    refine C (s := (u, s.2.1, "os.open")) (by decide) (by decide) (hi' _ _ hi) (fun x u hx hi => ?_) fun _ _ hi => H _ _ hi
    have cl (f : String) (l : List (Job O)) (u : U) (hi : Inv path fd Own Safe (u, l, f)) : Inv path fd Own Safe (u, { j with func := .close, fd := x } :: l, f) :=
      inv_push hi (.inl rfl)
    refine C (s := (u, s.2.1, "os.path.islink")) (by decide) (by decide) (hi' _ _ hi) (fun y u hy hi => C (s := (u, s.2.1, "os.path.islink")) (by decide) (by decide) hi (fun z u hz hi => B (s := (u, s.2.1, "os.path.islink")) hi
      (fun b u hb hi => ?_) fun _ _ hi => H _ _ (cl _ _ _ hi)) fun _ _ hi => H _ _ (cl _ _ _ hi)) fun _ _ hi => H _ _ (cl _ _ _ hi)
    split
    · exact H _ _ (cl _ _ _ hi)
    · rename_i hb'
      have own : Own x := T.same name j.fd st x y z hst hx hy hz (hb (by simpa using hb'))
      have hr : Inv path fd Own Safe (u, { j with func := .close, fd := x } :: { j with func := .rmdir } :: s.2.1, "os.scandir") := by
        refine cl _ _ _ ⟨hi.1, fun i h => ?_⟩
        rcases List.mem_cons.1 h with rfl | h
        · rcases hj with ⟨a, _, b, c⟩ | hj
          · exact .inr (.inl ⟨a, b, c⟩)
          · exact .inr (.inr hj)
        · exact hi.2 i h
      refine C (s := (u, _, "os.scandir")) (by decide) (by decide) hr (fun d u _ hi => C (s := (u, _, "os.scandir")) (by decide) (by decide) hi (fun it u _ hi => C (s := (u, _, "os.scandir")) (by decide) (by decide) hi (fun l u _ hi =>
        C (s := (u, _, "os.scandir")) (by decide) (by decide) hi (fun _ u _ hi => I (s := (u, _, "os.scandir")) hi (fun l u hi => ?_) fun _ _ hi => H _ _ hi) fun _ _ hi => H _ _ hi) fun e u hi =>
        C (s := (u, _, "os.scandir")) (by decide) (by decide) hi (fun _ _ _ hi => H _ _ hi) fun _ _ hi => H _ _ hi) fun _ _ hi => H _ _ hi) fun _ _ hi => H _ _ hi
      exact each_inv (Inv path fd Own Safe) (fun _ => True) (fun b x' s k _ hi K' => unlink_safe T onexc x j.path own b x' s k h hi K' H) l () _ (fun _ _ => trivial) hi K
  unfold openDir
  rcases hj with ⟨a, b, c, d⟩ | ⟨⟨e, a⟩, b⟩
  · rw [a]; dsimp only; rw [tries_bind, with_call, tries_low]
    exact C (s := s) (by decide) (by decide) hi (fun st u hst hi => by exact go st (.inr ⟨b, d, hst⟩) u hi) fun _ _ hi => H _ _ hi
  · rw [a]; dsimp only; rw [tries_bind, with_call, tries_low]
    exact C (s := s) (by decide) (by decide) hi (fun st u hst hi => by exact go st (.inl ⟨b, e, hst⟩) u hi) fun _ _ hi => H _ _ hi

theorem step_safe (T : InTree W path fd Own Safe) (onexc : O) (s : U × Keep O) : Kept (Inv path fd Own Safe) (step W onexc) s := by
  intro k h hi K H
  have C {n : String} {a : List O} {s : U × Keep O} {k : O → U → Prop} {h : O → U → Prop} (h1 : n ≠ "os.unlink(_, dir_fd=_)") (h2 : n ≠ "os.rmdir(_, dir_fd=_)") (hi : Inv path fd Own Safe s) (K : ∀ x u, Inv path fd Own Safe (u, s.2) → k x u)
      (H : ∀ x u, Inv path fd Own Safe (u, s.2) → h x u) : Tries (W.call n a s.1) k h :=
    tries_of (fun x s' e => K x s' ⟨by have := T.call n a s.1 h1 h2 hi.1; rwa [e] at this, hi.2⟩) fun x s' e => H x s' ⟨by have := T.call n a s.1 h1 h2 hi.1; rwa [e] at this, hi.2⟩
  rcases s with ⟨u, _ | ⟨j, rest⟩, f⟩
  · unfold step; pushV [tries_getC]; exact H _ _ hi
  have hr (f : String) : Inv path fd Own Safe (u, rest, f) := ⟨hi.1, fun i h => hi.2 i (List.mem_cons_of_mem _ h)⟩
  have hj : JobOk path fd Own j := hi.2 j List.mem_cons_self
  rw [step_is]; unfold StepIs; dsimp only
  have rep (e : O) (s : U × Keep O) (hi : Inv path fd Own Safe s) : Tries ((W.with (Keep O)).setattr "filename" e j.path s) (fun _ s => Tries ((W.with (Keep O)).call "_(_, _, _, direntry=_, dir_fd=_)"
      [onexc, (W.with (Keep O)).glob s.2.2, j.path, e, j.entry.getD (W.with (Keep O)).none, if j.func = .close then (W.with (Keep O)).none else j.fd] s) (fun _ s => k () s) h) h := by
    rw [with_setattr, tries_low]
    refine tries_of (fun x s' e' => ?_) fun x s' e' => H _ _ ⟨by have := T.setattr "filename" e j.path s.1 hi.1; rwa [e'] at this, hi.2⟩
    rw [with_call, tries_low]
    exact C (s := (s', s.2)) (by decide) (by decide) ⟨by have := T.setattr "filename" e j.path s.1 hi.1; rwa [e'] at this, hi.2⟩ (fun _ _ hi => K _ _ hi) fun _ _ hi => H _ _ hi
  have hh (e : O) (s : U × Keep O) (hi : Inv path fd Own Safe s) : Exc (W.with (Keep O)) "FileNotFoundError" (fun e s => if j.entry.isNone = true ∨ s.2.2 = "os.close" then Tries ((W.with (Keep O)).setattr "filename" e j.path s) (fun _ s =>
      Tries ((W.with (Keep O)).call "_(_, _, _, direntry=_, dir_fd=_)" [onexc, (W.with (Keep O)).glob s.2.2, j.path, e, j.entry.getD (W.with (Keep O)).none, if j.func = .close then (W.with (Keep O)).none else j.fd] s) (fun _ s => k () s) h) h
      else k () s) (Exc (W.with (Keep O)) "OSError" (fun e s => Tries ((W.with (Keep O)).setattr "filename" e j.path s) (fun _ s =>
      Tries ((W.with (Keep O)).call "_(_, _, _, direntry=_, dir_fd=_)" [onexc, (W.with (Keep O)).glob s.2.2, j.path, e, j.entry.getD (W.with (Keep O)).none, if j.func = .close then (W.with (Keep O)).none else j.fd] s) (fun _ s => k () s) h) h) h) e s := by
    dsimp only [Exc]; split
    · split
      · exact rep e s hi
      · exact K _ _ hi
    · split
      · exact rep e s hi
      · exact H _ _ hi
  have go (name : O) (s : U × Keep O) (hi : Inv path fd Own Safe s) (hn : j.entry = none → name = j.path) (K' : Unit → U × Keep O → Prop) (H' : O → U × Keep O → Prop) (hK : ∀ a s, Inv path fd Own Safe s → K' a s) (hH : ∀ a s, Inv path fd Own Safe s → H' a s) :
      match j.func with
      | .close => Do (W.with (Keep O)) H' "os.close(_)" [j.fd] s (K' ())
      | .rmdir => Do (W.with (Keep O)) H' "os.rmdir(_, dir_fd=_)" [name, j.fd] s (K' ())
      | .lstat => OpenIs W onexc name j s (K' ()) H' := by
    rcases x : j.func
    · dsimp only; rw [← open_is]
      refine open_safe T onexc name j ?_ s K' H' hi hK hH
      rcases hj with a | ⟨a, b, c⟩ | a
      · rw [x] at a; cases a
      · exact .inl ⟨a, (hn a).trans b, b, c⟩
      · exact .inr a
    · dsimp only [Do, Go]; rw [with_call, tries_low]
      exact C (by decide) (by decide) hi (fun _ _ hi => hK _ _ hi) fun _ _ hi => hH _ _ hi
    · dsimp only [Do, Go]; rw [with_call, tries_low]
      have hd : Own j.fd ∨ (name = path ∧ j.fd = fd) := by
        rcases hj with a | ⟨a, b, c⟩ | a
        · rw [x] at a; cases a
        · exact .inr ⟨(hn a).trans b, c⟩
        · exact .inl a.2
      exact tries_of (fun y s' e => hK _ _ ⟨by have := T.rmdir name j.fd s.1 hd hi.1; rwa [e] at this, hi.2⟩) fun y s' e => hH _ _ ⟨by have := T.rmdir name j.fd s.1 hd hi.1; rwa [e] at this, hi.2⟩
  rcases x : j.entry with _ | e
  · have := go j.path (u, rest, fnName j.func) (hr _) (fun _ => rfl) k _ K hh
    rw [x] at this; exact this
  · dsimp only [Go]; rw [with_attr, tries_low]
    refine tries_of (fun n s' e' => ?_) fun n s' e' => H _ _ ⟨by have := T.attr "name" e u hi.1; rwa [e'] at this, (hr "").2⟩
    have := go n (s', rest, fnName j.func) ⟨by have := T.attr "name" e u hi.1; rwa [e'] at this, (hr "").2⟩ (fun y => by rw [x] at y; cases y) k _ K hh
    rw [x] at this; exact this
/-- However `_rmtree_safe_fd` ends, everything outside of the tree is as it was, whatever `onexc` does with the errors (as long as it does no harm itself). -/
theorem rmtree_stays (p' fd onexc : O) (Own : O → Prop) (Safe : U → Prop) (hs : ∀ s, Safe s → Safe (W.test "isinstance(_, bytes)" [p'] s).2) (T : ∀ path, path = p' ∨ Gave W "os.fsdecode(_)" [p'] path → InTree W path fd Own Safe) (n : Nat) (s : U) (h : Safe s) :
    Safe (rmtreeSafe W n p' fd onexc s).2 := by
  suffices X : Tries (rmtreeSafe W n p' fd onexc s) (fun _ s => Safe s) fun _ s => Safe s by
    rcases y : rmtreeSafe W n p' fd onexc s with ⟨e | a, s'⟩ <;> rw [y] at X
    · rwa [tries_error] at X
    · rwa [tries_ok] at X
  have go (path : O) (T : InTree W path fd Own Safe) (s : U) (h : Safe s) : Tries (within ([{ func := .lstat, fd := fd, path := path, entry := none }], "")
      (whileX (W.with (Keep O)) (fun (_ : Unit) => do if (← getC).1.isEmpty = true then return .inr () else step W onexc; return .inl ()) n ()) (fun c => eachX (closeAll W onexc) c.1 ()) s) (fun _ s => Safe s) fun _ s => Safe s := by
    rw [tries_within]
    have cl (l : List (Job O)) (s : U) (k h : U → Prop) (hs : Safe s) (hk : ∀ s, Safe s → k s) (hh : ∀ s, Safe s → h s) : Tries (eachX (closeAll W onexc) l () s) (fun _ s => k s) fun _ s => h s := by
      refine each_inv Safe (fun _ => True) (fun b (x : Job O) s k _ hi K => ?_) l () s (fun _ _ => trivial) hs fun _ s hi => hk s hi
      unfold closeAll tell; push []; split
      · refine tries_of (fun _ s' e => K _ _ (by have := T.call "os.close(_)" [x.fd] s (by decide) (by decide) hi; rwa [e] at this)) fun y s' e => ?_
        have hi' : Safe s' := by have := T.call "os.close(_)" [x.fd] s (by decide) (by decide) hi; rwa [e] at this
        split
        · exact tries_of (fun z s'' e' => K _ _ (by have := T.call "_(_, _, _)" [onexc, W.glob "os.close", x.path, y] s' (by decide) (by decide) hi'; rwa [e'] at this)) fun z s'' e' => hh _ (by have := T.call "_(_, _, _)" [onexc, W.glob "os.close", x.path, y] s' (by decide) (by decide) hi'; rwa [e'] at this)
        · exact hh _ hi'
      · exact K _ _ hi
    refine while_inv (Inv path fd Own Safe) (fun s hi => cl _ _ _ _ hi.1 (fun _ h => h) fun _ h => h) (fun _ s k hi K => ?_) n () _ ⟨h, fun j hj => ?_⟩ fun _ s hi => cl _ _ _ _ hi.1 (fun _ h => h) fun _ h => h
    · push [tries_getC]; split
      · exact K _ _ hi
      · exact step_safe T onexc s _ _ hi (fun _ s hi => K _ s hi) fun _ s hi => cl _ _ _ _ hi.1 (fun _ h => h) fun _ h => h
    · rcases List.mem_singleton.1 hj with rfl; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  unfold rmtreeSafe; push []
  refine tries_of (fun b s' e => ?_) fun x s' e => by have := hs s h; rwa [e] at this
  have h' : Safe s' := by have := hs s h; rwa [e] at this
  split
  · refine tries_of (fun p s'' e' => go p (T p (.inr ⟨_, _, e'⟩)) s'' ?_) fun x s'' e' => ?_ <;> have := (T p' (.inl rfl)).call "os.fsdecode(_)" [p'] s' (by decide) (by decide) h' <;> rwa [e'] at this
  · exact go p' (T p' (.inl rfl)) s' h'
end
end PyLean.TextLibs.Sh
