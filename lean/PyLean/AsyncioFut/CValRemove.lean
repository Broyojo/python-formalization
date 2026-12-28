import PyLean.AsyncioFut.CValSpec

/-!
`remove_done_callback` of the C `Future` (`Modules/_asynciomodule.c:1136-1244`): what goes, what stays, and what comparisons that call back do.
-/

namespace PyLean.AsyncioFut.CVal

open PyLean.AsyncioFut.Val (Status Ctx Exn Obj M pure_run bind_run)

section
variable {L V Fn K R : Type} [DecidableEq Fn]

/-- The comparisons `callback == fn` along `fut_callbacks`, which is read again before each, from the place `i` on: the callbacks that are not
equal to `fn`, or the first exception. Two that are one object are equal without a call. -/
inductive Scan (P : Out L V Fn K R) (fn : Fn) : Nat → St L V Fn R → St L V Fn R → Except Nat (List (Fn × Ctx)) → Prop
  | stop {i s} : (s.fut.cbs.getD []).length ≤ i → Scan P fn i s s (.ok [])
  | drop {i s s1 s2 f ctx r} : (s.fut.cbs.getD [])[i]? = some (f, ctx) → same P f fn s = (s1, .ok true) →
      Scan P fn (i + 1) s1 s2 r → Scan P fn i s s2 r
  | keep {i s s1 s2 f ctx kept} : (s.fut.cbs.getD [])[i]? = some (f, ctx) → same P f fn s = (s1, .ok false) →
      Scan P fn (i + 1) s1 s2 (.ok kept) → Scan P fn i s s2 (.ok ((f, ctx) :: kept))
  | later {i s s1 s2 f ctx e} : (s.fut.cbs.getD [])[i]? = some (f, ctx) → same P f fn s = (s1, .ok false) →
      Scan P fn (i + 1) s1 s2 (.error e) → Scan P fn i s s2 (.error e)
  | raises {i s s1 f ctx e} : (s.fut.cbs.getD [])[i]? = some (f, ctx) → same P f fn s = (s1, .error e) → Scan P fn i s s1 (.error e)

/-- What is done with the list, `c0` callbacks having gone already. -/
def ListRemoved (P : Out L V Fn K R) (fn : Fn) (c0 : Int) (s : St L V Fn R) (r : Nat → Res L V Fn R (Option Int)) : Prop :=
  (s.fut.cbs.getD [] = [] → ∀ n, r n = (s.to { s.fut with cbs := none }, .ok (some c0))) ∧
  (∀ f ctx, s.fut.cbs = some [(f, ctx)] → ∀ n,
    (∀ s1 e, same P f fn s = (s1, .error e) → r n = (s1, .error e)) ∧
    (∀ s1, same P f fn s = (s1, .ok false) → r n = (s1, .ok (some c0))) ∧
    (∀ s1, same P f fn s = (s1, .ok true) → r n = (s1.to { s1.fut with cbs := none }, .ok (some (1 + c0))))) ∧
  (∀ l, s.fut.cbs = some l → 2 ≤ l.length →
    (∀ s1 e, Scan P fn 0 s s1 (.error e) → ∃ m, ∀ n, m ≤ n → r n = (s1, .error e)) ∧
    ∀ s1 kept, Scan P fn 0 s s1 (.ok kept) → ∃ m, ∀ n, m ≤ n →
      (kept = [] ∨ s1.fut.cbs = none → r n = (s1.to { s1.fut with cbs := none }, .ok (some (l.length + c0)))) ∧
      ∀ now, kept ≠ [] → s1.fut.cbs = some now →
        r n = (if kept.length = now.length then s1 else s1.to { s1.fut with cbs := some kept }, .ok (some (now.length - kept.length + c0))))

/-- **`remove_done_callback(fn)`**. For comparisons that change nothing (`b f` is the truth of `f == fn`): the callbacks that are `fn` itself or
equal to it go, all of them; the others stay in their places, the first in its slot, the rest in the list, in their order and with their
contexts; the result is how many went. For any comparisons: the first callback is compared, and an exception goes on; an equal one empties the
slot, whatever is in it then; the rest is `ListRemoved`. -/
def RemoveSpec (F : Out L V Fn K R → Nat → Fn → St L V Fn R → Res L V Fn R (Option Int)) : Prop :=
  ∀ (P : Out L V Fn K R) (fn : Fn), (∀ n, Uninit (F P n fn)) ∧ ∀ s : St L V Fn R, s.fut.loop.isSome →
    (∀ (b : Fn → Bool) (n : Nat), s.fut.all.length < n →
      (∀ c ∈ s.fut.all, c.1 ≠ fn → ∀ s1 ∈ [s, s.to { s.fut with cb0 := none }], P.eq c.1 fn s1 = (s1, .ok (b c.1))) →
      let stays (c : Fn × Ctx) : Bool := !(decide (c.1 = fn) || b c.1)
      let list := (s.fut.cbs.getD []).filter stays
      F P n fn s = (s.to { s.fut with cb0 := s.fut.cb0.filter stays, cbs := if list = [] then none else some list },
        .ok (some (s.fut.all.filter fun c => !stays c).length))) ∧
    (s.fut.cb0 = none → ListRemoved P fn 0 s fun n => F P n fn s) ∧
    ∀ f ctx, s.fut.cb0 = some (f, ctx) →
      (∀ s1 e, same P f fn s = (s1, .error e) → ∀ n, F P n fn s = (s1, .error e)) ∧
      (∀ s1, same P f fn s = (s1, .ok false) → ListRemoved P fn 0 s1 fun n => F P n fn s) ∧
      (∀ s1, same P f fn s = (s1, .ok true) → ListRemoved P fn 1 (s1.to { s1.fut with cb0 := none }) fun n => F P n fn s)

/-! ### Proofs -/

theorem scan_of (P : Out L V Fn K R) (fn : Fn) {i : Nat} {s s' : St L V Fn R} {r : Except Nat (List (Fn × Ctx))}
    (h : Scan P fn i s s' r) : ∃ m, ∀ n, m ≤ n → ∀ acc, scan P fn n i acc s = (s', r.map fun kept => some (acc ++ kept)) := by
  induction h with
  | stop h =>
    refine ⟨1, fun n hn acc => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [scan, bind_run, get_run, List.getElem?_eq_none h, pure_run, Except.map, List.append_nil]
  | drop h1 h2 _ ih =>
    obtain ⟨m, ih⟩ := ih
    refine ⟨m + 1, fun n hn acc => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 m) hn)
    simp only [scan, bind_run, get_run, h1, h2, ite_true]
    rw [ih n (by omega)]
  | keep h1 h2 _ ih =>
    obtain ⟨m, ih⟩ := ih
    refine ⟨m + 1, fun n hn acc => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 m) hn)
    simp only [scan, bind_run, get_run, h1, h2, Bool.false_eq_true, ite_false]
    rw [ih n (by omega)]; simp [Except.map]
  | later h1 h2 _ ih =>
    obtain ⟨m, ih⟩ := ih
    refine ⟨m + 1, fun n hn acc => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 m) hn)
    simp only [scan, bind_run, get_run, h1, h2, Bool.false_eq_true, ite_false]
    rw [ih n (by omega)]; rfl
  | raises h1 h2 =>
    refine ⟨1, fun n hn acc => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [scan, bind_run, get_run, h1, h2, Except.map]

/-- The loop for comparisons that change nothing. -/
theorem scan_quiet (P : Out L V Fn K R) (fn : Fn) (s : St L V Fn R) (l : List (Fn × Ctx)) (hl : s.fut.cbs.getD [] = l) (b : Fn → Bool)
    (hb : ∀ c ∈ l, same P c.1 fn s = (s, .ok (b c.1))) :
    ∀ (k n i : Nat) (acc : List (Fn × Ctx)), l.length - i = k → k < n →
      scan P fn n i acc s = (s, .ok (some (acc ++ (l.drop i).filter fun c => !b c.1))) := by
  intro k
  induction k with
  | zero =>
    intro n i acc hk hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have : l.length ≤ i := by omega
    simp only [scan, bind_run, get_run, hl, List.getElem?_eq_none this, pure_run, List.drop_eq_nil_of_le this, List.filter_nil, List.append_nil]
  | succ k ih =>
    intro n i acc hk hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have hi : i < l.length := by omega
    have hd : l.drop i = l[i] :: l.drop (i + 1) := (List.drop_eq_getElem_cons hi)
    have hc := hb l[i] (List.getElem_mem hi)
    have e : l[i]? = some (l[i].1, l[i].2) := List.getElem?_eq_getElem hi
    simp only [scan, bind_run, get_run, hl, e, hc]
    cases hx : b l[i].1
    · simp only [Bool.false_eq_true, ite_false]
      rw [ih n (i + 1) _ (by omega) (by omega), hd, List.filter_cons]
      simp [hx]
    · simp only [ite_true]
      rw [ih n (i + 1) _ (by omega) (by omega), hd, List.filter_cons]
      simp [hx]

theorem removeList_spec (P : Out L V Fn K R) (fn : Fn) (c0 : Int) (s : St L V Fn R) :
    ListRemoved P fn c0 s fun n => removeList P n fn c0 s := by
  refine ⟨fun h n => ?_, fun f ctx h n => ⟨fun s1 e hc => ?_, fun s1 hc => ?_, fun s1 hc => ?_⟩, fun l h hl => ⟨fun s1 e hs => ?_, fun s1 kept hs => ?_⟩⟩
  · cases hc : s.fut.cbs with
    | none =>
      simp only [removeList, bind_run, get_run, hc, pure_run, St.to]
      rw [← hc]
    | some l =>
      rw [hc] at h; simp only [Option.getD_some] at h; subst h
      simp [removeList, bind_run, hc, St.to]
  · simp [removeList, bind_run, h, hc]
  · simp [removeList, bind_run, h, hc]
  · simp [removeList, bind_run, h, hc, St.to]
  · obtain ⟨m, hm⟩ := scan_of P fn hs
    refine ⟨m, fun n hn => ?_⟩
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp only [List.length_nil, List.length_cons] at hl
    · omega
    · omega
    · simp only [removeList, bind_run, get_run, h, hm n hn, Except.map]
  · obtain ⟨m, hm⟩ := scan_of P fn hs
    refine ⟨m, fun n hn => ?_⟩
    have key : removeList P n fn c0 s = finishRemove l.length c0 kept s1 := by
      rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp only [List.length_nil, List.length_cons] at hl
      · omega
      · omega
      · simp only [removeList, bind_run, get_run, h, hm n hn, Except.map, List.nil_append]
    refine ⟨fun hk => ?_, fun now hk hn => ?_⟩
    · have hk : kept = [] ∨ s1.fut.cbs.isNone = true := by simpa using hk
      dsimp only
      rw [key]
      simp only [finishRemove, bind_run, get_run, hk, ite_true, modFut_run, pure_run, St.to]
    · dsimp only
      rw [key]
      by_cases he : kept.length = now.length <;> simp [finishRemove, bind_run, hk, hn, he, St.to]

theorem same_quiet (P : Out L V Fn K R) (fn f : Fn) (s : St L V Fn R) (b : Bool) (h : f ≠ fn → P.eq f fn s = (s, .ok b)) :
    same P f fn s = (s, .ok (decide (f = fn) || b)) := by
  unfold same
  by_cases hf : f = fn
  · simp [hf]
  · simp [hf, h hf]

theorem removeList_quiet (P : Out L V Fn K R) (fn : Fn) (c0 : Int) (s : St L V Fn R) (b : Fn → Bool) (n : Nat) (l : List (Fn × Ctx))
    (hl : s.fut.cbs.getD [] = l) (hn : l.length < n) (hb : ∀ c ∈ l, same P c.1 fn s = (s, .ok (b c.1))) :
    removeList P n fn c0 s = (s.to { s.fut with cbs := if l.filter (fun c => !b c.1) = [] then none else some (l.filter fun c => !b c.1) },
      .ok (some (((l.filter fun c => b c.1).length : Int) + c0))) := by
  have cnt : ∀ l : List (Fn × Ctx), (l.filter fun c => b c.1).length + (l.filter fun c => !b c.1).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih => cases hx : b c.1 <;> simp [List.filter_cons, hx] <;> omega
  rcases l with _ | ⟨⟨f, ctx⟩, _ | ⟨y, l⟩⟩
  · have := (removeList_spec P fn c0 s).1 hl n
    dsimp only at this
    rw [this]; simp
  · have hc : s.fut.cbs = some [(f, ctx)] := by
      cases h : s.fut.cbs with
      | none => rw [h] at hl; cases hl
      | some x => rw [h] at hl; exact congrArg some hl
    obtain ⟨-, h2, h3⟩ := (removeList_spec P fn c0 s).2.1 f ctx hc n
    have h1 := hb (f, ctx) (by simp)
    cases hx : b f
    · rw [hx] at h1
      have := h2 s h1
      dsimp only at this
      rw [this]
      simp only [List.filter_cons, hx, List.filter_nil, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.length_nil, St.to]
      simp [← hc]
    · rw [hx] at h1
      have := h3 s h1
      dsimp only at this
      rw [this]
      simp [List.filter_cons, hx]
  · have hc : s.fut.cbs = some ((f, ctx) :: y :: l) := by
      cases h : s.fut.cbs with
      | none => rw [h] at hl; cases hl
      | some x => rw [h] at hl; exact congrArg some hl
    have hs := scan_quiet P fn s _ hl b hb _ n 0 [] rfl (by simpa using hn)
    rw [List.drop_zero, List.nil_append] at hs
    have key : removeList P n fn c0 s = finishRemove ((f, ctx) :: y :: l).length c0 (((f, ctx) :: y :: l).filter fun c => !b c.1) s := by
      simp only [removeList, bind_run, get_run, hc, hs]
    rw [key]
    have hcnt := cnt ((f, ctx) :: y :: l)
    generalize hk : ((f, ctx) :: y :: l).filter (fun c => !b c.1) = kept at *
    generalize ((f, ctx) :: y :: l).filter (fun c => b c.1) = gone at *
    by_cases h0 : kept = []
    · subst h0
      simp only [finishRemove, bind_run, get_run, hc, true_or, ite_true, modFut_run, pure_run, St.to]
      simp only [List.length_nil, Nat.add_zero] at hcnt
      rw [hcnt]
    · have hr : (((f, ctx) :: y :: l).length : Int) - kept.length + c0 = gone.length + c0 := by omega
      by_cases he : kept.length = ((f, ctx) :: y :: l).length
      · have : kept = (f, ctx) :: y :: l := by
          rw [← hk] at he ⊢
          exact List.filter_eq_self.2 (List.length_filter_eq_length_iff.1 he)
        simp only [finishRemove, bind_run, get_run, hc, h0, false_or, Option.isNone_some, Bool.false_eq_true, ite_false, Option.getD_some, he,
          ne_eq, not_true_eq_false, pure_run, St.to]
        rw [← he, ← hr, he, this, ← hc]
      · simp only [finishRemove, bind_run, get_run, hc, h0, false_or, Option.isNone_some, Bool.false_eq_true, ite_false, Option.getD_some, he,
          ne_eq, not_false_eq_true, ite_true, modFut_run, pure_run, St.to, hr]

theorem removeDone_spec : RemoveSpec (L := L) (V := V) (Fn := Fn) (K := K) (R := R) removeDone := by
  intro P fn
  refine ⟨fun n s h => ?_, fun s h => ⟨fun b n hn hb => ?_, fun h0 => ?_, fun f ctx h0 => ⟨fun s1 e hc n => ?_, fun s1 hc => ?_, fun s1 hc => ?_⟩⟩⟩
  · simp only [removeDone, bind_run, alive_no h, raised]
  · obtain ⟨l, h⟩ := some_of h
    let gone (g : Fn) : Bool := decide (g = fn) || b g
    have h1 : ∀ c ∈ s.fut.all, same P c.1 fn s = (s, .ok (gone c.1)) := fun c hc => same_quiet P fn c.1 s _ fun hn => hb c hc hn s (by simp)
    cases h0 : s.fut.cb0 with
    | none =>
      have ha : s.fut.all = s.fut.cbs.getD [] := by simp [Fut.all, h0]
      have key : removeDone P n fn s = removeList P n fn 0 s := by simp only [removeDone, bind_run, alive_ok h, get_run, h0]
      rw [key, removeList_quiet P fn 0 s gone n _ rfl (by rw [← ha]; exact hn) (by rw [← ha]; exact h1), ha]
      simp [gone, St.to, h0]
    | some p =>
      obtain ⟨f, ctx⟩ := p
      have ha : s.fut.all = (f, ctx) :: s.fut.cbs.getD [] := by simp [Fut.all, h0]
      have hf := h1 (f, ctx) (by simp [ha])
      have hlen : (s.fut.cbs.getD []).length < n := by rw [ha] at hn; simp only [List.length_cons] at hn; omega
      cases hx : gone f
      · rw [hx] at hf
        have key : removeDone P n fn s = removeList P n fn 0 s := by
          simp only [removeDone, bind_run, alive_ok h, get_run, h0, hf, Bool.false_eq_true, ite_false]
        rw [key, removeList_quiet P fn 0 s gone n _ rfl hlen (fun c hc => h1 c (by simp [ha, hc])), ha]
        have hx' : (decide (f = fn) || b f) = false := hx
        simp [gone, St.to, List.filter_cons, Option.filter, hx', h0]
      · rw [hx] at hf
        have key : removeDone P n fn s = removeList P n fn 1 (s.to { s.fut with cb0 := none }) := by
          simp only [removeDone, bind_run, alive_ok h, get_run, h0, hf, ite_true, modFut_run, St.to]
        have h2 : ∀ c ∈ s.fut.cbs.getD [], same P c.1 fn (s.to { s.fut with cb0 := none }) = (s.to { s.fut with cb0 := none }, .ok (gone c.1)) :=
          fun c hc => same_quiet P fn c.1 _ _ fun hn => hb c (by simp [ha, hc]) hn _ (by simp)
        rw [key, removeList_quiet P fn 1 (s.to { s.fut with cb0 := none }) gone n (s.fut.cbs.getD []) rfl hlen h2, ha]
        have hx' : (decide (f = fn) || b f) = true := hx
        simp [gone, St.to, List.filter_cons, Option.filter, hx']
  · obtain ⟨l, h⟩ := some_of h
    have key : (fun n => removeDone P n fn s) = fun n => removeList P n fn 0 s := by
      funext n; simp only [removeDone, bind_run, alive_ok h, get_run, h0]
    rw [key]; exact removeList_spec P fn 0 s
  · obtain ⟨l, h⟩ := some_of h
    simp only [removeDone, bind_run, alive_ok h, get_run, h0, hc]
  · obtain ⟨l, h⟩ := some_of h
    have key : (fun n => removeDone P n fn s) = fun n => removeList P n fn 0 s1 := by
      funext n; simp only [removeDone, bind_run, alive_ok h, get_run, h0, hc, Bool.false_eq_true, ite_false]
    rw [key]; exact removeList_spec P fn 0 s1
  · obtain ⟨l, h⟩ := some_of h
    have key : (fun n => removeDone P n fn s) = fun n => removeList P n fn 1 (s1.to { s1.fut with cb0 := none }) := by
      funext n; simp only [removeDone, bind_run, alive_ok h, get_run, h0, hc, ite_true, modFut_run, St.to]
    rw [key]; exact removeList_spec P fn 1 _

end

/-- `remove_done_callback` of every future. -/
def Remove : Prop := ∀ (L V Fn K R : Type) (_ : DecidableEq Fn), RemoveSpec (L := L) (V := V) (Fn := Fn) (K := K) (R := R) removeDone
theorem remove_proven : Remove := fun _ _ _ _ _ _ => removeDone_spec

end PyLean.AsyncioFut.CVal
