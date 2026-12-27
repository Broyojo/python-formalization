import PyLean.CoreLibs.SelectMod.MapWorld
import PyLean.CoreLibs.SelectMod.PollsWrongDefs

/-! The map of a selector over `poll`, `epoll` or `devpoll`, and what the lower selector has, under any calls -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SelectMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod (tie arg)
open PyLean.CoreLibs.Cli (bind_run pure_run raise_run tryX raise)

section
variable (E : Env) (n : Nat) (f : File) (ev : Int) (x : Val) (d : Dict) (l : Int → Option Int) (b : List (List Val))
/-- `_fileobj_lookup` as a step -/
theorem look_step (hn : d.length < n) : ∃ b' t, (E.WB n).call "_._fileobj_lookup(_)" [self, f.val] ⟨⟨d, l⟩, b⟩ = (match find E d f with | some i => .ok (.int i) | none => .error (.exc "ValueError" t), ⟨⟨d, l⟩, b'⟩) := by
  obtain ⟨b', t, h⟩ := lookup_run E n f d l b hn
  exact ⟨b', t, (congrFun (t_same E.W0 _ _) _).trans h⟩
theorem bad_run (W : World (Store Sel) Val) (u : Store Sel) (h1 : W.truth = E.W0.truth) (h2 : W.int = E.W0.int) (h3 : ∀ a, W.call "_ & _" a = E.W0.call "_ & _" a) : badEvents W (.int ev) u = (.ok (badEv ev), u) := by
  unfold badEvents badEv
  by_cases h : ev = 0 <;> simp [bind_run, pure_run, h1, h2, h3, w_truth, w_int, w_and, Val.truth, h]
theorem implReg_run (hn : d.length < n) : ∃ b' t, implRegister (E.WB n) (self, f.val, .int ev, some x) ⟨⟨d, l⟩, b⟩ =
    (if badEv ev = true then (.error (.exc "ValueError" t), ⟨⟨d, l⟩, b'⟩) else match find E d f with
      | none => (.error (.exc "ValueError" t), ⟨⟨d, l⟩, b'⟩)
      | some i => if (d.get i).isSome = true then (.error (.exc "KeyError" t), ⟨⟨d, l⟩, b'⟩) else (.ok (Key.val ⟨f, i, ev, x⟩), ⟨⟨d ++ [(i, ⟨f, i, ev, x⟩)], l⟩, b'⟩)) := by
  obtain ⟨b', t, h⟩ := look_step E n f d l b hn
  have hb := fun u => bad_run E ev (E.WB n) u rfl rfl fun a => t_call _ _ _ (by decide)
  unfold implRegister
  by_cases h0 : badEv ev = true
  · refine ⟨b, [.str (Cli.cs "Invalid events: ")], ?_⟩; simp only [bind_run, hb, h0, ite_true]; unfold Env.WB; run []
  · have h0 : badEv ev = false := by simpa using h0
    rcases hf : find E d f with _ | i
    · refine ⟨b', t, ?_⟩; simp only [hf] at h; simp [bind_run, hb, h0, h]
    · simp only [hf] at h
      by_cases h1 : (d.get i).isSome = true
      · refine ⟨b', [.str (Cli.cs " (FD " ++ Cli.cs ") is already registered")], ?_⟩
        simp only [bind_run, hb, h0, h, Bool.false_eq_true, ite_false]; unfold Env.WB; run [h1]
      · refine ⟨b', t, ?_⟩
        simp only [bind_run, hb, h0, h, Bool.false_eq_true, ite_false]; unfold Env.WB; run [h1, Dict.put]
theorem implUnreg_run (hn : d.length < n) : ∃ b' t, implUnregister (E.WB n) (self, f.val) ⟨⟨d, l⟩, b⟩ = (match find E d f with
      | none => (.error (.exc "ValueError" t), ⟨⟨d, l⟩, b'⟩)
      | some i => match d.get i with
        | none => (.error (.exc "KeyError" t), ⟨⟨d, l⟩, b'⟩)
        | some k => (.ok k.val, ⟨⟨d.del i, l⟩, b'⟩)) := by
  obtain ⟨b', t, h⟩ := look_step E n f d l b hn
  have ha : ∀ u, (E.WB n).attr "_fd_to_key" self u = (.ok (.obj "_fd_to_key"), u) := fun _ => rfl
  have he : ∀ c e t, (E.WB n).isExc c (.exc e t) = (c == e) := fun _ _ _ => rfl
  have hp : ∀ a, (E.WB n).call "_.pop(_)" a = E.W0.call "_.pop(_)" a := fun a => t_call _ _ _ (by decide)
  unfold implUnregister
  rcases hf : find E d f with _ | i
  · refine ⟨b', t, ?_⟩; simp only [hf] at h; simp [bind_run, tryX, on, ha, h, he]
  · simp only [hf] at h
    rcases hg : d.get i with _ | k
    · refine ⟨b', [.str (Cli.cs " is not registered")], ?_⟩; simp only [bind_run, tryX, on, ha, h, hp, w_pop, hg, he]; unfold noCause Env.WB; run []
    · refine ⟨b', t, ?_⟩; simp [bind_run, tryX, on, ha, h, hp, w_pop, hg]
/-- What the lower selector does with a descriptor, in the world of the methods -/
theorem mask_run (u : Store Sel) : maskOf (E.WC n) (.int ev) self u = (.ok (.int (lowOf ev)), u) := by
  unfold maskOf andAttr lowOf bitOr0 Env.WC Env.WB
  by_cases h1 : andI ev 1 = 0 <;> by_cases h2 : andI ev 2 = 0 <;> run [h1, h2, Val.truth]
theorem get_mem {d : Dict} {i : Int} {k : Key} (h : d.get i = some k) : (i, k) ∈ d := by
  unfold Dict.get at h
  rcases hf : d.find? (fun p => p.1 == i) with _ | p
  · simp [hf] at h
  · have h1 := List.find?_some hf; have h2 := List.mem_of_find?_eq_some hf
    simp [hf] at h; simp at h1; subst h; subst h1; exact h2
theorem get_some {d : Dict} {p : Int × Key} (h : p ∈ d) : (d.get p.1).isSome = true := by
  unfold Dict.get; simp only [Option.isSome_map, List.find?_isSome]; exact ⟨p, h, by simp⟩
/-- The numbers of the keys are those of the dict, and the lower selector has the same descriptors with the events of the keys. -/
structure Inv (s : Sel) : Prop where
  fd : ∀ p ∈ s.keys, p.2.fd = p.1
  low : ∀ i, s.low i = (s.keys.get i).map fun k => lowOf k.ev
theorem find_isSome {E : Env} {d : Dict} {f : File} {i : Int} (H : ∀ p ∈ d, p.2.fd = p.1) (h : find E d f = some i) : f.fdOf E = some i ∨ (f.fdOf E = none ∧ (d.get i).isSome = true) := by
  unfold find at h
  rcases hf : f.fdOf E with _ | j
  · simp only [hf] at h
    rcases hg : d.find? (fun p => decide (p.2.file = f)) with _ | p
    · simp [hg] at h
    · simp [hg] at h
      have hp := List.mem_of_find?_eq_some hg
      exact .inr ⟨rfl, by rw [← h, H p hp]; exact get_some hp⟩
  · simp only [hf] at h; exact .inl h
theorem get_append {d : Dict} {i : Int} {k : Key} (j : Int) (h : d.get i = none) : (d ++ [(i, k)]).get j = if j = i then some k else d.get j := by
  unfold Dict.get at h ⊢
  rw [List.find?_append]
  by_cases e : j = i
  · subst e; simp at h; rw [List.find?_eq_none.mpr (by simpa using h)]; simp
  · have e' : ¬i = j := fun h => e h.symm
    simp [e, e']
theorem get_del {d : Dict} {i : Int} (j : Int) : (d.del i).get j = if j = i then none else d.get j := by
  unfold Dict.get Dict.del
  rw [List.find?_filter]
  by_cases e : j = i
  · subst e; simp
  · simp only [e, ite_false]; congr 2; funext p
    by_cases h : p.1 = j
    · simp [h, e]
    · simp [h]
theorem del_append {d : Dict} {i : Int} {k : Key} (h : d.get i = none) : (d ++ [(i, k)]).del i = d := by
  unfold Dict.get at h; unfold Dict.del
  rw [List.filter_append]
  have : ∀ p ∈ d, p.1 ≠ i := by simpa using h
  simp; exact fun a b h => this (a, b) h
theorem get_put {d : Dict} {i : Int} {k : Key} (j : Int) (h : (d.get i).isSome = true) : (d.put i k).get j = if j = i then some k else d.get j := by
  unfold Dict.put; rw [ite_eq_left h]
  by_cases e' : j = i
  · subst e'; rw [ite_eq_left rfl]
    induction d with
    | nil => simp [Dict.get] at h
    | cons p d ih =>
      unfold Dict.get at h ih ⊢
      by_cases e : p.1 = j
      · simp only [List.map_cons, e, ite_true, List.find?_cons, beq_self_eq_true, Option.map_some]
      · have e2 : (p.1 == j) = false := beq_eq_false_iff_ne.mpr e
        simp only [List.find?_cons, e2] at h
        simp only [List.map_cons, e, ite_false, List.find?_cons, e2]; exact ih h
  · rw [ite_eq_right e']; clear h
    have e2 : (i == j) = false := beq_eq_false_iff_ne.mpr fun h => e' h.symm
    induction d with
    | nil => rfl
    | cons p d ih =>
      unfold Dict.get at ih ⊢
      by_cases e : p.1 = i
      · simp only [List.map_cons, e, ite_true, List.find?_cons, e2]; exact ih
      · rcases e3 : p.1 == j <;> simp only [List.map_cons, e, ite_false, List.find?_cons, e3]
        · exact ih
end

/-! ### The calls of a program -/

inductive Op where
  | register (f : File) (ev : Int) (x : Val)
  | unregister (f : File)
  | modify (f : File) (ev : Int) (x : Val)
def Op.run (E : Env) (n : Nat) : Op → M (Store Sel) Val Val
  | .register f ev x => pollRegister (E.WC n) (self, f.val, .int ev, some x)
  | .unregister f => pollUnregister (E.WC n) (self, f.val)
  | .modify f ev x => pollModify (E.WC n) (self, f.val, .int ev, some x)
def differ (E : Env) (a b : Val) : Bool := match neT E a b with | .ok r => r | .error _ => false
/-- What a finite map does: the outcome, an exception by its class, and the new map -/
def Op.spec (E : Env) (d : Dict) : Op → Except String Val × Dict
  | .register f ev x => if badEv ev = true then (.error "ValueError", d) else match find E d f with
    | none => (.error "ValueError", d)
    | some i => if (d.get i).isSome = true then (.error "KeyError", d) else match E.fail with
      | some c => (.error c, d)
      | none => (.ok (Key.val ⟨f, i, ev, x⟩), d ++ [(i, ⟨f, i, ev, x⟩)])
  | .unregister f => match find E d f with
    | none => (.error "ValueError", d)
    | some i => match d.get i with
      | none => (.error "KeyError", d)
      | some k => (match E.fail with | some c => if c = "OSError" then .ok k.val else .error c | none => .ok k.val, d.del i)
  | .modify f ev x => match find E d f with
    | none => (.error "ValueError", d)
    | some i => match d.get i with
      | none => (.error "KeyError", d)
      | some k =>
        if ev ≠ k.ev ∧ E.fail.isSome = true then (.error (E.fail.getD ""), d.del i)
        else if ev ≠ k.ev ∨ differ E x k.data = true then (.ok (Key.val { k with ev := ev, data := x }), d.put i { k with ev := ev, data := x }) else (.ok k.val, d)
section
variable {E : Env} {n : Nat} {d : Dict} {l : Int → Option Int} (b : List (List Val))
theorem low_fail {i : Int} {s : Sel} {v m} {c : String} (h : E.fail = some c) : lowCall E i s v m = (.error (.exc c []), { s with low := setLow s.low i none }) := by unfold lowCall; rw [h]
theorem low_reg {i : Int} {s : Sel} {v} (h : E.fail = none) : lowCall E i s v none = (.ok .none, { s with low := setLow s.low i v }) := by unfold lowCall; rw [h]
theorem low_have {i : Int} {s : Sel} {v} {c : String} (h : E.fail = none) (h' : (s.low i).isNone = false) : lowCall E i s v (some c) = (.ok .none, { s with low := setLow s.low i v }) := by unfold lowCall; rw [h]; simp [h']
theorem c_reg (a : List Val) (u : Store Sel) : (E.WC n).call "super().register(_, _, _)" a u = implRegister (E.WB n) (arg a 0, arg a 1, arg a 2, some (arg a 3)) u :=
  (congrFun (t_call _ _ _ (by decide)) u).trans (congrFun (t_same _ _ _) u)
theorem c_unreg (a : List Val) (u : Store Sel) : (E.WC n).call "super().unregister(_)" a u = implUnregister (E.WB n) (arg a 0, arg a 1) u := congrFun (t_same _ _ _) u
theorem c_look (a : List Val) (u : Store Sel) : (E.WC n).call "_._fileobj_lookup(_)" a u = (E.WB n).call "_._fileobj_lookup(_)" a u := (congrFun (t_call _ _ _ (by decide)) u).trans (congrFun (t_call _ _ _ (by decide)) u)
theorem c_other {c : String} (a : List Val) (h1 : c ≠ "super().register(_, _, _)") (h2 : c ≠ "super().unregister(_)") (h3 : c ≠ "_._fileobj_lookup(_)") : (E.WC n).call c a = E.W0.call c a :=
  (t_call _ _ _ h2).trans ((t_call _ _ _ h1).trans (t_call _ _ _ h3))
theorem c_attr : (E.WC n).attr = E.W0.attr := rfl
theorem c_isExc : (E.WC n).isExc = E.W0.isExc := rfl
/-- What one call does -/
def Does (E : Env) (n : Nat) (o : Op) (d : Dict) (l : Int → Option Int) (b : List (List Val)) : Prop :=
  ∃ l' b', cls (o.run E n ⟨⟨d, l⟩, b⟩).1 = (o.spec E d).1 ∧ (o.run E n ⟨⟨d, l⟩, b⟩).2 = ⟨⟨(o.spec E d).2, l'⟩, b'⟩ ∧ Inv ⟨(o.spec E d).2, l'⟩
theorem register_does (f : File) (ev : Int) (x : Val) (hn : d.length + 1 < n) (H : Inv ⟨d, l⟩) : Does E n (.register f ev x) d l b := by
  obtain ⟨b1, t, h⟩ := implReg_run E n f ev x d l b (by omega)
  unfold Does Op.run Op.spec pollRegister
  by_cases h0 : badEv ev = true
  · simp only [h0, ite_true] at h ⊢
    exact ⟨l, b1, by simp [bind_run, c_reg, arg, h, cls], by simp [bind_run, c_reg, arg, h], H⟩
  simp only [h0, ite_false, Bool.false_eq_true] at h ⊢
  rcases hf : find E d f with _ | i
  · simp only [hf] at h ⊢
    exact ⟨l, b1, by simp [bind_run, c_reg, arg, h, cls], by simp [bind_run, c_reg, arg, h], H⟩
  simp only [hf] at h ⊢
  rcases hg : d.get i with _ | k
  · simp only [hg, Option.isSome_none, Bool.false_eq_true, ite_false] at h ⊢
    rcases hE : E.fail with _ | c
    · refine ⟨setLow l i (some (lowOf ev)), b1, ?_, ?_, ?_, ?_⟩
      · simp [bind_run, pure_run, tryX, c_reg, arg, h, mask_run, c_attr, w_low, w_fd, do_, c_other, w_lreg, low_reg hE, cls]
      · simp [bind_run, pure_run, tryX, c_reg, arg, h, mask_run, c_attr, w_low, w_fd, do_, c_other, w_lreg, low_reg hE]
      · intro p hp; rcases List.mem_append.mp hp with h1 | h1
        · exact H.fd p h1
        · simp at h1; subst h1; rfl
      · intro j; dsimp only; rw [get_append j hg]; unfold setLow
        by_cases e : j = i
        · simp [e]
        · simp only [e, ite_false]; exact H.low j
    · obtain ⟨b2, t2, h2⟩ := implUnreg_run E n f (d ++ [(i, ⟨f, i, ev, x⟩)]) (setLow l i none) b1 (by simp; omega)
      have hf2 : find E (d ++ [(i, ⟨f, i, ev, x⟩)]) f = some i := by
        rcases find_isSome H.fd hf with h | ⟨_, h⟩
        · unfold find; rw [h]
        · rw [hg] at h; cases h
      simp only [hf2, get_append i hg, ite_true, del_append hg] at h2
      refine ⟨setLow l i none, b2, ?_, ?_, H.fd, ?_⟩
      · simp [bind_run, pure_run, raise_run, tryX, PyLean.TextLibs.Lg.onAll, undo, c_reg, c_unreg, arg, h, h2, mask_run, c_attr, w_low, w_fd, do_, c_other, w_lreg, low_fail hE, cls]
      · simp [bind_run, pure_run, raise_run, tryX, PyLean.TextLibs.Lg.onAll, undo, c_reg, c_unreg, arg, h, h2, mask_run, c_attr, w_low, w_fd, do_, c_other, w_lreg, low_fail hE]
      · intro j; dsimp only; unfold setLow
        by_cases e : j = i
        · simp [e, hg]
        · simp only [e, ite_false]; exact H.low j
  · simp only [hg, Option.isSome_some, ite_true] at h ⊢
    exact ⟨l, b1, by simp [bind_run, c_reg, arg, h, cls], by simp [bind_run, c_reg, arg, h], H⟩
theorem inv_del {i : Int} (H : Inv ⟨d, l⟩) : Inv ⟨d.del i, setLow l i none⟩ := by
  refine ⟨fun p hp => H.fd p (List.mem_filter.mp hp).1, fun j => ?_⟩
  dsimp only; rw [get_del]; unfold setLow
  by_cases e : j = i
  · simp [e]
  · simp only [e, ite_false]; exact H.low j
theorem unregister_does (f : File) (hn : d.length + 1 < n) (H : Inv ⟨d, l⟩) : Does E n (.unregister f) d l b := by
  obtain ⟨b1, t, h⟩ := implUnreg_run E n f d l b (by omega)
  unfold Does Op.run Op.spec pollUnregister
  rcases hf : find E d f with _ | i
  · simp only [hf] at h ⊢
    exact ⟨l, b1, by simp [bind_run, c_unreg, arg, h, cls], by simp [bind_run, c_unreg, arg, h], H⟩
  simp only [hf] at h ⊢
  rcases hg : d.get i with _ | k
  · simp only [hg] at h ⊢
    exact ⟨l, b1, by simp [bind_run, c_unreg, arg, h, cls], by simp [bind_run, c_unreg, arg, h], H⟩
  simp only [hg] at h ⊢
  have hk : k.fd = i := H.fd _ (get_mem hg)
  have hl : ((⟨d.del i, l⟩ : Sel).low i).isNone = false := by show (l i).isNone = false; have := H.low i; simp only [hg] at this; rw [this]; rfl
  refine ⟨setLow l i none, b1, ?_, ?_, inv_del H⟩ <;> rcases hE : E.fail with _ | c
  · simp [bind_run, pure_run, tryX, on, c_unreg, arg, h, c_attr, w_low, w_fd, do_, c_other, w_lunreg, hk, low_have hE hl, cls]
  · by_cases hc : c = "OSError"
    · simp [bind_run, pure_run, tryX, on, c_unreg, arg, h, c_attr, c_isExc, w_isExc, w_low, w_fd, do_, c_other, w_lunreg, hk, low_fail hE, cls, hc]
    · have hc' : ¬"OSError" = c := fun h => hc h.symm
      simp [bind_run, pure_run, tryX, on, c_unreg, arg, h, c_attr, c_isExc, w_isExc, w_low, w_fd, do_, c_other, w_lunreg, hk, low_fail hE, cls, hc, hc']
  · simp [bind_run, pure_run, tryX, on, c_unreg, arg, h, c_attr, w_low, w_fd, do_, c_other, w_lunreg, hk, low_have hE hl]
  · by_cases hc : c = "OSError"
    · simp [bind_run, pure_run, tryX, on, c_unreg, arg, h, c_attr, c_isExc, w_isExc, w_low, w_fd, do_, c_other, w_lunreg, hk, low_fail hE, hc]
    · have hc' : ¬"OSError" = c := fun h => hc h.symm
      simp [bind_run, pure_run, tryX, on, c_unreg, arg, h, c_attr, c_isExc, w_isExc, w_low, w_fd, do_, c_other, w_lunreg, hk, low_fail hE, hc']
theorem ne_int (a b : Int) : neT E (.int a) (.int b) = .ok (a != b) := rfl
theorem key_run (f : File) (hn : d.length < n) : ∃ b' t, pollKey (E.WC n) self f.val ⟨⟨d, l⟩, b⟩ = (match find E d f with
      | none => .error (.exc "ValueError" t)
      | some i => match d.get i with
        | none => .error (.exc "KeyError" t)
        | some k => .ok k.val, ⟨⟨d, l⟩, b'⟩) := by
  obtain ⟨b', t, h⟩ := look_step E n f d l b hn
  unfold pollKey
  rcases hf : find E d f with _ | i
  · refine ⟨b', t, ?_⟩; simp only [hf] at h; simp [bind_run, tryX, on, c_attr, w_keys, c_look, h, c_isExc, w_isExc]
  · simp only [hf] at h
    rcases hg : d.get i with _ | k
    · refine ⟨b', [.str (Cli.cs " is not registered")], ?_⟩
      simp only [bind_run, tryX, on, c_attr, w_keys, c_look, h]
      unfold noCause Env.WC Env.WB; run [hg]
    · refine ⟨b', t, ?_⟩; simp [bind_run, tryX, on, c_attr, w_keys, c_look, h, c_other, w_item, hg]
theorem length_put {i : Int} {k : Key} (h : (d.get i).isSome = true) : (d.put i k).length = d.length := by unfold Dict.put; rw [ite_eq_left h, List.length_map]
theorem put_mem {i : Int} {k : Key} {p : Int × Key} (h : (d.get i).isSome = true) (hp : p ∈ d.put i k) : p = (i, k) ∨ p ∈ d := by
  unfold Dict.put at hp; rw [ite_eq_left h] at hp
  obtain ⟨q, h1, h2⟩ := List.mem_map.mp hp
  by_cases e : q.1 = i
  · simp only [e, ite_true] at h2; exact .inl h2.symm
  · simp only [e, ite_false] at h2; exact .inr (h2 ▸ h1)
theorem modify_does (f : File) (ev : Int) (x : Val) (hn : d.length + 1 < n) (H : Inv ⟨d, l⟩) (hne : ∀ a b, ∃ r, E.ne a b = .ok r) : Does E n (.modify f ev x) d l b := by
  obtain ⟨b1, t, h⟩ := key_run (E := E) (l := l) b f (n := n) (d := d) (by omega)
  have hT : ∀ a b, ∃ r, neT E a b = .ok r := by 
    intro a b; unfold neT; split
    · exact ⟨_, rfl⟩
    · exact hne _ _
  unfold Does Op.run Op.spec pollModify
  rcases hf : find E d f with _ | i
  · simp only [hf] at h ⊢
    exact ⟨l, b1, by simp [bind_run, h, cls], by simp [bind_run, h], H⟩
  simp only [hf] at h ⊢
  rcases hg : d.get i with _ | k
  · simp only [hg] at h ⊢
    exact ⟨l, b1, by simp [bind_run, h, cls], by simp [bind_run, h], H⟩
  simp only [hg] at h ⊢
  have hk : k.fd = i := H.fd _ (get_mem hg)
  have hs : (d.get i).isSome = true := by rw [hg]; rfl
  have hl : ((⟨d, l⟩ : Sel).low i).isNone = false := by show (l i).isNone = false; have := H.low i; simp only [hg] at this; rw [this]; rfl
  obtain ⟨r, hr⟩ := hT x k.data
  have hd : differ E x k.data = r := by unfold differ; rw [hr]
  have t1 : (E.WC n).test = E.W0.test := rfl
  by_cases he : ev = k.ev
  · simp only [he, ne_eq, not_true_eq_false, false_and, ite_false, false_or, hd]
    cases r
    · refine ⟨l, b1, ?_, ?_, H⟩ <;> simp [bind_run, pure_run, h, c_attr, w_events, w_data, t1, w_ne, ne_int, hr, cls]
    · simp only [ite_true]
      refine ⟨l, b1, ?_, ?_, fun p hp => ?_, fun j => ?_⟩
      · simp [bind_run, pure_run, h, c_attr, w_events, w_data, t1, w_ne, ne_int, hr, cls, c_other, w_replace, w_keys, w_fd, do_, w_put]
      · simp [bind_run, pure_run, h, c_attr, w_events, w_data, t1, w_ne, ne_int, hr, c_other, w_replace, w_keys, w_fd, do_, w_put, hk]
      · rcases put_mem hs hp with h1 | h1
        · subst h1; exact hk
        · exact H.fd p h1
      · have := H.low j; dsimp only at this ⊢; rw [get_put j hs]
        by_cases e : j = i
        · subst e; rw [this, hg]; simp
        · simp only [e, ite_false]; exact this
  · have he' : (ev != k.ev) = true := by simpa using he
    rcases hE : E.fail with _ | c
    · simp only [ne_eq, he, not_false_eq_true, Option.isSome_none, Bool.false_eq_true, and_false, ite_false, true_or, ite_true]
      refine ⟨setLow l i (some (lowOf ev)), b1, ?_, ?_, fun p hp => ?_, fun j => ?_⟩
      · simp [bind_run, pure_run, h, c_attr, w_events, w_data, t1, w_ne, ne_int, hr, he, cls, c_other, w_replace, w_keys, w_low, w_fd, do_, w_put, pollChange, mask_run, tryX, w_lmod, hk, low_have hE hl]
      · simp [bind_run, pure_run, h, c_attr, w_events, w_data, t1, w_ne, ne_int, hr, he, c_other, w_replace, w_keys, w_low, w_fd, do_, w_put, pollChange, mask_run, tryX, w_lmod, hk, low_have hE hl]
      · rcases put_mem hs hp with h1 | h1
        · subst h1; exact hk
        · exact H.fd p h1
      · have := H.low j; dsimp only at this ⊢; rw [get_put j hs]; unfold setLow
        by_cases e : j = i
        · simp [e]
        · simp only [e, ite_false]; exact this
    · simp only [ne_eq, he, not_false_eq_true, Option.isSome_some, and_self, ite_true]
      obtain ⟨b2, t2, h2⟩ := implUnreg_run E n f d (setLow l i none) b1 (by omega)
      simp only [hf, hg] at h2
      refine ⟨setLow l i none, b2, ?_, ?_, inv_del H⟩
      · simp [bind_run, pure_run, raise_run, h, c_attr, w_events, w_data, t1, w_ne, ne_int, hr, he, cls, c_other, w_low, w_fd, do_, pollChange, undo, PyLean.TextLibs.Lg.onAll, mask_run, tryX, w_lmod, hk, low_fail hE, c_unreg, arg, h2]
      · simp [bind_run, pure_run, raise_run, h, c_attr, w_events, w_data, t1, w_ne, ne_int, hr, he, c_other, w_low, w_fd, do_, pollChange, undo, PyLean.TextLibs.Lg.onAll, mask_run, tryX, w_lmod, hk, low_fail hE, c_unreg, arg, h2]
theorem spec_length (o : Op) : (o.spec E d).2.length ≤ d.length + 1 := by
  have hdel : ∀ i, (d.del i).length ≤ d.length + 1 := fun i => Nat.le_succ_of_le (List.length_filter_le _ _)
  cases o <;> unfold Op.spec <;> dsimp only
  · split
    · simp
    · split
      · simp
      · split
        · simp
        · split <;> simp
  · split
    · simp
    · split
      · simp
      · exact hdel _
  · split
    · simp
    · split
      · simp
      · rename_i hg
        split
        · exact hdel _
        · split
          · rw [length_put (by rw [hg]; rfl)]; omega
          · simp
end

/-- The outcomes of the calls, one after the other, also after exceptions, and the last state -/
def runAll (run : Env → Nat → Op → M (Store Sel) Val Val) (n : Nat) : List (Env × Op) → Store Sel → List (Except String Val) × Store Sel
  | [], u => ([], u)
  | (E, o) :: r, u => let p := run E n o u; let q := runAll run n r p.2; (cls p.1 :: q.1, q.2)
def specAll : List (Env × Op) → Dict → List (Except String Val) × Dict
  | [], d => ([], d)
  | (E, o) :: r, d => let p := o.spec E d; let q := specAll r p.2; (p.1 :: q.1, q.2)
def new : Store Sel := ⟨⟨[], fun _ => none⟩, []⟩
/-- The outcomes and the map are those of a finite map, and the lower selector has the same descriptors with the events of their keys. The comparison of the data does not raise. -/
def MapLaw (run : Env → Nat → Op → M (Store Sel) Val Val) : Prop := ∀ (c : List (Env × Op)) (n : Nat), c.length + 1 < n → (∀ p ∈ c, ∀ a b, ∃ r, p.1.ne a b = .ok r) →
  (runAll run n c new).1 = (specAll c []).1 ∧ (runAll run n c new).2.s.keys = (specAll c []).2 ∧ ∀ i, (runAll run n c new).2.s.low i = ((specAll c []).2.get i).map fun k => lowOf k.ev
def SelectorMap : Prop := MapLaw fun E n o => o.run E n
theorem selectorMap_proven : SelectorMap := by
  have key : ∀ (c : List (Env × Op)) (n : Nat) (d : Dict) l b, d.length + c.length + 1 < n → (∀ p ∈ c, ∀ a b, ∃ r, p.1.ne a b = .ok r) → Inv ⟨d, l⟩ →
      (runAll (fun E n o => o.run E n) n c ⟨⟨d, l⟩, b⟩).1 = (specAll c d).1 ∧ (runAll (fun E n o => o.run E n) n c ⟨⟨d, l⟩, b⟩).2.s.keys = (specAll c d).2 ∧
      ∀ i, (runAll (fun E n o => o.run E n) n c ⟨⟨d, l⟩, b⟩).2.s.low i = ((specAll c d).2.get i).map fun k => lowOf k.ev := by
    intro c; induction c with
    | nil => intro n d l b hn _ H; exact ⟨rfl, rfl, H.low⟩
    | cons p c ih =>
      obtain ⟨E, o⟩ := p
      intro n d l b hn hne H
      simp only [List.length_cons] at hn
      have hD : Does E n o d l b := by
        cases o with
        | register f ev x => exact register_does b f ev x (by omega) H
        | unregister f => exact unregister_does b f (by omega) H
        | modify f ev x => exact modify_does b f ev x (by omega) H (hne _ (List.mem_cons_self ..))
      obtain ⟨l', b', h1, h2, h3⟩ := hD
      have hs := spec_length (E := E) (d := d) o
      obtain ⟨i1, i2, i3⟩ := ih n (o.spec E d).2 l' b' (by omega) (fun p hp => hne p (List.mem_cons_of_mem _ hp)) h3
      simp only [runAll, specAll, h1, h2]
      exact ⟨by rw [i1], i2, i3⟩
  intro c n hn hne
  exact key c n [] _ _ (by simpa using hn) hne ⟨(fun p hp => by cases hp), fun i => rfl⟩

/-! ### Wrong functions -/

def fine : Env := ⟨fun _ => none, none, fun _ _ => .ok false⟩
def refuses : Env := { fine with fail := some "OSError" }
theorem fine_ne (E : Env) (h : E.ne = fine.ne) : ∀ a b, ∃ r, E.ne a b = .ok r := by rw [h]; exact fun _ _ => ⟨false, rfl⟩
/-- With a `register` that leaves the key there after an error of the lower selector -/
def badRegister (E : Env) (n : Nat) : Op → M (Store Sel) Val Val
  | .register f ev x => pollRegister_w1 (E.WC n) (self, f.val, .int ev, some x)
  | o => o.run E n
/-- With an `unregister` that does not tell the lower selector -/
def badUnregister (E : Env) (n : Nat) : Op → M (Store Sel) Val Val
  | .unregister f => pollUnregister_w1 (E.WC n) (self, f.val)
  | o => o.run E n
theorem selectorMap_wrong1 : ¬MapLaw badRegister := fun h =>
  absurd (congrArg List.length (h [(refuses, .register (.num 3) 1 .none)] 9 (by decide) (by simpa using fine_ne refuses rfl)).2.1) (by decide +kernel)
theorem selectorMap_wrong2 : ¬MapLaw badUnregister := fun h =>
  absurd ((h [(fine, .register (.num 3) 1 .none), (fine, .unregister (.num 3))] 9 (by decide) (by simpa using fine_ne fine rfl)).2.2 3) (by decide +kernel)

/-! ### What is false -/

/-- The lower selector always has the events of the keys, whatever the comparison of the data does. -/
def SelectorSync : Prop := ∀ (c : List (Env × Op)) (n : Nat), c.length + 1 < n → ∀ i, let s := (runAll (fun E n o => o.run E n) n c new).2.s; s.low i = (s.keys.get i).map fun k => lowOf k.ev
/-- `modify` from reading to writing, with data whose comparison raises: the key says 1, for reading, and the lower selector has 4, for writing. -/
theorem selectorSync_refuted : ¬SelectorSync := fun h =>
  absurd (h [(fine, .register (.num 3) 1 .none), ({ fine with ne := fun _ _ => .error (.exc "ValueError" []) }, .modify (.num 3) 2 .none)] 9 (by decide) 3) (by decide +kernel)
def failed : Except Val Val → Bool | .error _ => true | .ok _ => false
/-- `modify` raises for events that `register` does not take. -/
def ModifyRejects : Prop := ∀ (E : Env) (n : Nat) (f : File) (ev : Int) (x : Val) (u : Store Sel), badEv ev = true → failed ((Op.modify f ev x).run E n u).1 = true
/-- `modify(3, 0)` after `register(3, EVENT_READ)` gives a key. -/
theorem modifyRejects_refuted : ¬ModifyRejects := fun h =>
  absurd (h fine 9 (.num 3) 0 .none (runAll (fun E n o => o.run E n) 9 [(fine, .register (.num 3) 1 .none)] new).2 (by decide)) (by decide +kernel)
end PyLean.CoreLibs.SelectMod
