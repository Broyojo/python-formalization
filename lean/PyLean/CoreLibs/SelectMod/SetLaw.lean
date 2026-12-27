import PyLean.CoreLibs.SelectMod.MapLaw
import PyLean.CoreLibs.SelectMod.MapsWrongDefs

/-! The map of `SelectSelector` and its two sets, under any calls -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SelectMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.SubprocMod (tie arg)
open PyLean.CoreLibs.Cli (bind_run pure_run raise_run tryX raise)

/-- `self.unregister` and `self.register` inside `modify` are those of the class. -/
def Env.WS (E : Env) (n : Nat) : World (Store Sel) Val := tie (tie (E.WC n) "_.unregister(_)" fun a => selUnregister (E.WC n) (arg a 0, arg a 1)) "_.register(_, _, _)" fun a => selRegister (E.WC n) (arg a 0, arg a 1, arg a 2, some (arg a 3))
def Op.runSet (E : Env) (n : Nat) : Op → M (Store Sel) Val Val
  | .register f ev x => selRegister (E.WC n) (self, f.val, .int ev, some x)
  | .unregister f => selUnregister (E.WC n) (self, f.val)
  | .modify f ev x => implModify (E.WS n) (self, f.val, .int ev, some x)
/-- What a finite map does; nothing refuses a descriptor. `modify` with other events is `unregister` and `register`. -/
def Op.specSet (E : Env) (d : Dict) : Op → Except String Val × Dict
  | .register f ev x => (Op.register f ev x).spec { E with fail := none } d
  | .unregister f => (Op.unregister f).spec { E with fail := none } d
  | .modify f ev x => match find E d f with
    | none => (.error "ValueError", d)
    | some i => match d.get i with
      | none => (.error "KeyError", d)
      | some k =>
        if ev ≠ k.ev then (Op.register f ev x).spec { E with fail := none } (d.del i)
        else if differ E x k.data = true then (.ok (Key.val { k with data := x }), d.put i { k with data := x }) else (.ok k.val, d)
structure InvS (s : Sel) : Prop where
  fd : ∀ p ∈ s.keys, p.2.fd = p.1
  ev : ∀ p ∈ s.keys, p.2.ev ∈ [1, 2, 3]
  low : ∀ i, s.low i = (s.keys.get i).map (·.ev)
theorem good_ev {ev : Int} (h : badEv ev = false) : ev ∈ [1, 2, 3] := by
  unfold badEv at h
  simp at h
  obtain ⟨h0, h1⟩ := h
  rcases ev with a | a
  · have h2 : a - (a &&& 3) = 0 := by have : ((a - (a &&& 3) : Nat) : Int) = 0 := h1; exact_mod_cast this
    have h3 : a &&& 3 ≤ 3 := Nat.and_le_right
    have h4 : a ≤ 3 := by omega
    have h5 : a ≠ 0 := fun h => h0 (by subst h; rfl)
    have : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases this with h | h | h <;> subst h <;> decide
  · change Int.negSucc (a ||| 3) = 0 at h1; cases h1
section
variable {E : Env} {n : Nat} {d : Dict} {l : Int → Option Int} (b : List (List Val))
def DoesS (E : Env) (n : Nat) (m : M (Store Sel) Val Val) (r : Except String Val × Dict) (d : Dict) (l : Int → Option Int) (b : List (List Val)) : Prop :=
  ∃ l' b', cls (m ⟨⟨d, l⟩, b⟩).1 = r.1 ∧ (m ⟨⟨d, l⟩, b⟩).2 = ⟨⟨r.2, l'⟩, b'⟩ ∧ InvS ⟨r.2, l'⟩
theorem setLow_setLow (l : Int → Option Int) (i : Int) (a c : Option Int) : setLow (setLow l i a) i c = setLow l i c := by funext j; unfold setLow; by_cases h : j = i <;> simp [h]
theorem setLow_same (l : Int → Option Int) (i : Int) (a : Option Int) : setLow l i a i = a := by simp [setLow]
def addLow (l : Int → Option Int) (i : Int) (w : String) (ev bit : Int) : Int → Option Int := if andI ev bit = 0 then l else setLow l i (some (orI ((l i).getD 0) (setBit w)))
theorem add_run (k : Key) (ev bit : Int) (w : String) (hw : ∀ u, E.W0.attr w self u = (.ok (.obj w), u)) : addFor (E.WC n) self k.val (.int ev) (.int bit) w ⟨⟨d, l⟩, b⟩ = (.ok (), ⟨⟨d, addLow l k.fd w ev bit⟩, b⟩) := by
  have ht : (E.WC n).truth = E.W0.truth := rfl
  unfold addFor addLow
  by_cases h : andI ev bit = 0 <;> simp [bind_run, pure_run, c_other, w_and, ht, w_truth, Val.truth, h, c_attr, hw, w_fd, do_, w_add]
theorem addLow_both (i ev : Int) (h : ev ∈ [1, 2, 3]) (hl : l i = none) : addLow (addLow l i "_readers" ev 1) i "_writers" ev 2 = setLow l i (some ev) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have a1 : andI 1 1 = 1 := by decide
  have a2 : andI 1 2 = 0 := by decide
  have a3 : andI 2 1 = 0 := by decide
  have a4 : andI 2 2 = 2 := by decide
  have a5 : andI 3 1 = 1 := by decide
  have a6 : andI 3 2 = 2 := by decide
  have o1 : orI 0 1 = 1 := by decide
  have o2 : orI 0 2 = 2 := by decide
  have o3 : orI 1 2 = 3 := by decide
  rcases h with e | e | e <;> subst e <;> simp [addLow, a1, a2, a3, a4, a5, a6, hl, setLow_same, setLow_setLow, setBit, o1, o2, o3]
theorem sreg_does (f : File) (ev : Int) (x : Val) (hn : d.length < n) (H : InvS ⟨d, l⟩) : DoesS E n (selRegister (E.WC n) (self, f.val, .int ev, some x)) ((Op.register f ev x).spec { E with fail := none } d) d l b := by
  obtain ⟨b1, t, h⟩ := implReg_run E n f ev x d l b hn
  have hF : find { E with fail := none } d f = find E d f := rfl
  unfold DoesS Op.spec
  by_cases h0 : badEv ev = true
  · simp only [h0, ite_true] at h ⊢
    exact ⟨l, b1, by simp [selRegister, bind_run, c_reg, arg, h, cls], by simp [selRegister, bind_run, c_reg, arg, h], H⟩
  have hev := good_ev (by simpa using h0)
  simp only [h0, ite_false, Bool.false_eq_true, hF] at h ⊢
  rcases hf : find E d f with _ | i
  · simp only [hf] at h ⊢
    exact ⟨l, b1, by simp [selRegister, bind_run, c_reg, arg, h, cls], by simp [selRegister, bind_run, c_reg, arg, h], H⟩
  simp only [hf] at h ⊢
  rcases hg : d.get i with _ | k
  · simp only [hg, Option.isSome_none, Bool.false_eq_true, ite_false] at h ⊢
    have hl : l i = none := by have := H.low i; simp only [hg] at this; exact this
    obtain ⟨l', hl'⟩ : ∃ l', l' = setLow l i (some ev) := ⟨_, rfl⟩
    have hr : (selRegister (E.WC n) (self, f.val, .int ev, some x)) ⟨⟨d, l⟩, b⟩ = (.ok (Key.val ⟨f, i, ev, x⟩), ⟨⟨d ++ [(i, ⟨f, i, ev, x⟩)], l'⟩, b1⟩) := by
      have hi : ∀ j, (E.WC n).int j = .int j := fun _ => rfl
      rw [hl', ← addLow_both i ev hev hl]
      unfold selRegister
      simp [bind_run, pure_run, c_reg, arg, h, hi, add_run b1 _ _ _ "_readers" (fun u => w_readers u), add_run b1 _ _ _ "_writers" (fun u => w_writers u)]
    refine ⟨l', b1, by rw [hr]; rfl, by rw [hr], fun p hp => ?_, fun p hp => ?_, fun j => ?_⟩
    · rcases List.mem_append.mp hp with h1 | h1
      · exact H.fd p h1
      · simp at h1; subst h1; rfl
    · rcases List.mem_append.mp hp with h1 | h1
      · exact H.ev p h1
      · simp at h1; subst h1; exact hev
    · dsimp only; rw [get_append j hg, hl']; unfold setLow
      by_cases e : j = i
      · simp [e]
      · simp only [e, ite_false]; exact H.low j
  · simp only [hg, Option.isSome_some, ite_true] at h ⊢
    exact ⟨l, b1, by simp [selRegister, bind_run, c_reg, arg, h, cls], by simp [selRegister, bind_run, c_reg, arg, h], H⟩
theorem sunreg_does (f : File) (hn : d.length < n) (H : InvS ⟨d, l⟩) : DoesS E n (selUnregister (E.WC n) (self, f.val)) ((Op.unregister f).spec { E with fail := none } d) d l b := by
  obtain ⟨b1, t, h⟩ := implUnreg_run E n f d l b hn
  have hF : find { E with fail := none } d f = find E d f := rfl
  unfold DoesS Op.spec selUnregister
  simp only [hF]
  rcases hf : find E d f with _ | i
  · simp only [hf] at h ⊢
    exact ⟨l, b1, by simp [bind_run, c_unreg, arg, h, cls], by simp [bind_run, c_unreg, arg, h], H⟩
  simp only [hf] at h ⊢
  rcases hg : d.get i with _ | k
  · simp only [hg] at h ⊢
    exact ⟨l, b1, by simp [bind_run, c_unreg, arg, h, cls], by simp [bind_run, c_unreg, arg, h], H⟩
  simp only [hg] at h ⊢
  have hk : k.fd = i := H.fd _ (get_mem hg)
  have hev := H.ev _ (get_mem hg)
  have hl : l i = some k.ev := by have := H.low i; simp only [hg] at this; exact this
  have hz : ∀ e ∈ [(1 : Int), 2, 3], noZero (andI ((noZero (andI e (3 - 1))).getD 0) (3 - 2)) = none := by decide
  refine ⟨setLow l i none, b1, ?_, ?_, fun p hp => H.fd p (List.mem_filter.mp hp).1, fun p hp => H.ev p (List.mem_filter.mp hp).1, fun j => ?_⟩
  · simp [bind_run, pure_run, c_unreg, arg, h, c_attr, w_readers, w_writers, w_fd, do_, c_other, w_discard, cls]
  · simp [bind_run, pure_run, c_unreg, arg, h, c_attr, w_readers, w_writers, w_fd, do_, c_other, w_discard, hk, setLow_setLow, setLow_same, hl, setBit]
    exact congrArg _ (hz _ hev)
  · dsimp only; rw [get_del]; unfold setLow
    by_cases e : j = i
    · simp [e]
    · simp only [e, ite_false]; exact H.low j
theorem s_un (a : List Val) (u : Store Sel) : (E.WS n).call "_.unregister(_)" a u = selUnregister (E.WC n) (arg a 0, arg a 1) u := (congrFun (t_call _ _ _ (by decide)) u).trans (congrFun (t_same _ _ _) u)
theorem s_reg (a : List Val) (u : Store Sel) : (E.WS n).call "_.register(_, _, _)" a u = selRegister (E.WC n) (arg a 0, arg a 1, arg a 2, some (arg a 3)) u := congrFun (t_same _ _ _) u
theorem s_other {c : String} (a : List Val) (h1 : c ≠ "_.unregister(_)") (h2 : c ≠ "_.register(_, _, _)") : (E.WS n).call c a = (E.WC n).call c a := (t_call _ _ _ h2).trans (t_call _ _ _ h1)
theorem s_attr : (E.WS n).attr = E.W0.attr := rfl
/-- The two bodies for the key of a file object are the same. -/
theorem keyOf_eq (f : File) (u : Store Sel) : keyOf (E.WS n) self f.val u = pollKey (E.WC n) self f.val u := rfl
theorem smod_does (f : File) (ev : Int) (x : Val) (hn : d.length < n) (H : InvS ⟨d, l⟩) (hne : ∀ a b, ∃ r, E.ne a b = .ok r) : DoesS E n (implModify (E.WS n) (self, f.val, .int ev, some x)) ((Op.modify f ev x).specSet E d) d l b := by
  obtain ⟨b1, t, h⟩ := key_run (E := E) (l := l) b f (n := n) (d := d) hn
  have hT : ∀ a b, ∃ r, neT E a b = .ok r := by
    intro a b; unfold neT; split
    · exact ⟨_, rfl⟩
    · exact hne _ _
  unfold DoesS Op.specSet implModify
  dsimp only
  rcases hf : find E d f with _ | i
  · simp only [hf] at h ⊢
    exact ⟨l, b1, by simp [bind_run, keyOf_eq, h, cls], by simp [bind_run, keyOf_eq, h], H⟩
  simp only [hf] at h ⊢
  rcases hg : d.get i with _ | k
  · simp only [hg] at h ⊢
    exact ⟨l, b1, by simp [bind_run, keyOf_eq, h, cls], by simp [bind_run, keyOf_eq, h], H⟩
  simp only [hg] at h ⊢
  have hk : k.fd = i := H.fd _ (get_mem hg)
  have hs : (d.get i).isSome = true := by rw [hg]; rfl
  have t1 : (E.WS n).test = E.W0.test := rfl
  by_cases he : ev = k.ev
  · obtain ⟨r, hr⟩ := hT x k.data
    have hd : differ E x k.data = r := by unfold differ; rw [hr]
    simp only [he, ne_eq, not_true_eq_false, ite_false, hd]
    cases r
    · refine ⟨l, b1, ?_, ?_, H⟩ <;> simp [bind_run, pure_run, keyOf_eq, h, s_attr, w_events, w_data, t1, w_ne, ne_int, hr, cls]
    · simp only [ite_true]
      refine ⟨l, b1, ?_, ?_, fun p hp => ?_, fun p hp => ?_, fun j => ?_⟩
      · simp [bind_run, pure_run, keyOf_eq, h, s_attr, w_events, w_data, t1, w_ne, ne_int, hr, cls, s_other, c_other, w_replaceData, storeKey, w_keys, w_fd, do_, w_put]
      · simp [bind_run, pure_run, keyOf_eq, h, s_attr, w_events, w_data, t1, w_ne, ne_int, hr, s_other, c_other, w_replaceData, storeKey, w_keys, w_fd, do_, w_put, hk]
      · rcases put_mem hs hp with h1 | h1
        · subst h1; exact hk
        · exact H.fd p h1
      · rcases put_mem hs hp with h1 | h1
        · subst h1; exact H.ev (i, k) (get_mem hg)
        · exact H.ev p h1
      · have := H.low j; dsimp only at this ⊢; rw [get_put j hs]
        by_cases e : j = i
        · subst e; rw [this, hg]; simp
        · simp only [e, ite_false]; exact this
  · have he' : (ev != k.ev) = true := by simpa using he
    simp only [ne_eq, he, not_false_eq_true, ite_true]
    obtain ⟨l2, b2, u1, u2, u3⟩ := sunreg_does (E := E) (l := l) (n := n) (d := d) b1 f hn H
    have hs2 : (Op.unregister f).spec { E with fail := none } d = (.ok k.val, d.del i) := by
      have hF : find { E with fail := none } d f = find E d f := rfl
      simp only [Op.spec, hF, hf, hg]
    rw [hs2] at u1 u2 u3
    obtain ⟨l3, b3, v1, v2, v3⟩ := sreg_does (E := E) (l := l2) (n := n) (d := d.del i) b2 f ev x (Nat.lt_of_le_of_lt (List.length_filter_le _ _) hn) u3
    have hu : ∃ v, selUnregister (E.WC n) (self, f.val) ⟨⟨d, l⟩, b1⟩ = (.ok v, ⟨⟨d.del i, l2⟩, b2⟩) := by
      rcases hq : selUnregister (E.WC n) (self, f.val) ⟨⟨d, l⟩, b1⟩ with ⟨e | v, w⟩
      · rw [hq] at u1; cases e <;> cases u1
      · rw [hq] at u2; exact ⟨v, by dsimp only at u2; rw [u2]⟩
    obtain ⟨v, hu⟩ := hu
    refine ⟨l3, b3, ?_, ?_, v3⟩
    · rw [← v1]; simp [bind_run, pure_run, keyOf_eq, h, s_attr, w_events, t1, w_ne, ne_int, he, s_un, s_reg, arg, hu, do_]
    · rw [← v2]; simp [bind_run, pure_run, keyOf_eq, h, s_attr, w_events, t1, w_ne, ne_int, he, s_un, s_reg, arg, hu, do_]
end
def specSetAll : List (Env × Op) → Dict → List (Except String Val) × Dict
  | [], d => ([], d)
  | (E, o) :: r, d => let p := o.specSet E d; let q := specSetAll r p.2; (p.1 :: q.1, q.2)
/-- The outcomes and the map are those of a finite map, each number is in `_readers` if and only if it has a key with the bit 1 in its events, and in `_writers` if and only if it has one with the bit 2. -/
def SetLaw (run : Env → Nat → Op → M (Store Sel) Val Val) : Prop := ∀ (c : List (Env × Op)) (n : Nat), c.length < n → (∀ p ∈ c, ∀ a b, ∃ r, p.1.ne a b = .ok r) →
  (runAll run n c new).1 = (specSetAll c []).1 ∧ (runAll run n c new).2.s.keys = (specSetAll c []).2 ∧ ∀ i, (runAll run n c new).2.s.low i = ((specSetAll c []).2.get i).map (·.ev)
def SelectorSets : Prop := SetLaw fun E n o => o.runSet E n
theorem specSet_length (E : Env) (d : Dict) (o : Op) : (o.specSet E d).2.length ≤ d.length + 1 := by
  cases o with
  | register f ev x => exact spec_length _
  | unregister f => exact spec_length _
  | modify f ev x =>
    unfold Op.specSet; dsimp only
    split
    · simp
    · split
      · simp
      · rename_i hg
        split
        · exact Nat.le_trans (spec_length _) (Nat.succ_le_succ (List.length_filter_le _ _))
        · split
          · rw [length_put (by rw [hg]; rfl)]; omega
          · simp
theorem selectorSets_proven : SelectorSets := by
  have key : ∀ (c : List (Env × Op)) (n : Nat) (d : Dict) l b, d.length + c.length < n → (∀ p ∈ c, ∀ a b, ∃ r, p.1.ne a b = .ok r) → InvS ⟨d, l⟩ →
      (runAll (fun E n o => o.runSet E n) n c ⟨⟨d, l⟩, b⟩).1 = (specSetAll c d).1 ∧ (runAll (fun E n o => o.runSet E n) n c ⟨⟨d, l⟩, b⟩).2.s.keys = (specSetAll c d).2 ∧
      ∀ i, (runAll (fun E n o => o.runSet E n) n c ⟨⟨d, l⟩, b⟩).2.s.low i = ((specSetAll c d).2.get i).map (·.ev) := by
    intro c; induction c with
    | nil => intro n d l b hn _ H; exact ⟨rfl, rfl, H.low⟩
    | cons p c ih =>
      obtain ⟨E, o⟩ := p
      intro n d l b hn hne H
      simp only [List.length_cons] at hn
      have hD : DoesS E n (o.runSet E n) (o.specSet E d) d l b := by
        cases o with
        | register f ev x => exact sreg_does b f ev x (by omega) H
        | unregister f => exact sunreg_does b f (by omega) H
        | modify f ev x => exact smod_does b f ev x (by omega) H (hne _ (List.mem_cons_self ..))
      obtain ⟨l', b', h1, h2, h3⟩ := hD
      have hs := specSet_length E d o
      obtain ⟨i1, i2, i3⟩ := ih n (o.specSet E d).2 l' b' (by omega) (fun p hp => hne p (List.mem_cons_of_mem _ hp)) h3
      simp only [runAll, specSetAll, h1, h2]
      exact ⟨by rw [i1], i2, i3⟩
  intro c n hn hne
  exact key c n [] _ _ (by simpa using hn) hne ⟨(fun p hp => by cases hp), (fun p hp => by cases hp), fun i => rfl⟩
/-- With an `unregister` that goes on waiting until one can write -/
def badSet (E : Env) (n : Nat) : Op → M (Store Sel) Val Val
  | .unregister f => selUnregister_w1 (E.WC n) (self, f.val)
  | o => o.runSet E n
theorem selectorSets_wrong : ¬SetLaw badSet := fun h =>
  absurd ((h [(fine, .register (.num 3) 2 .none), (fine, .unregister (.num 3))] 9 (by decide) (by simpa using fine_ne fine rfl)).2.2 3) (by decide +kernel)
end PyLean.CoreLibs.SelectMod
