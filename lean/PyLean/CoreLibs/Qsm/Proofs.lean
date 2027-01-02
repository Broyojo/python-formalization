import PyLean.CoreLibs.Qsm.Ring

/-! The functions of Modules/_queuemodule.c do what the laws say. -/

namespace PyLean.CoreLibs.Qsm
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
section
variable {O S : Type} (W : World O S)

theorem init_law (s : St O S) : InitSays W s (init_ W s) := by
  unfold InitSays init_
  rcases W.calloc 8 8 s.rest with ⟨_ | p, x⟩
  · rfl
  · have h : Holds (⟨0, 0, 8, 0, some p, List.replicate 8 none⟩ : Buf O) [] := .inr ⟨Nat.le_refl _, by dsimp only; omega, rfl, rfl, by dsimp only; omega, rfl, fun i hi => by
      dsimp only at hi ⊢; rw [Nat.zero_add, Nat.mod_eq_of_lt hi, List.getElem?_replicate, if_pos hi]; rfl⟩
    have g := Good.of h (fun _ => rfl)
    exact ⟨rfl, rfl, g.1, g.2, rfl, rfl⟩

theorem resize_eq (n : Nat) (s : St O S) {l : List O} (h : Holds s.buf l) (hn : s.buf.num ≤ max 8 n) :
    if max 8 n = s.buf.cap then resize_ W n s = (0, s)
    else match newArray W (max 8 n) s.buf.mem s.rest with
      | (none, x) => resize_ W n s = (-1, { s with rest := x })
      | (some p, x) => ∃ i, resize_ W n s = (0, { s with buf := ⟨s.buf.num, 0, max 8 n, s.buf.num, some p, i⟩, rest := x }) ∧ Holds ⟨s.buf.num, 0, max 8 n, s.buf.num, some p, i⟩ l := by
  unfold resize_ newArray
  dsimp only
  split
  · rfl
  · rcases W.calloc (max 8 n) 8 s.rest with ⟨_ | p, x⟩
    · rfl
    · exact ⟨_, rfl, resized h (by omega) hn p⟩

theorem resize_law (n : Nat) (s : St O S) (h : Good s.buf) (hn : s.buf.num ≤ max 8 n) : ResizeSays W n s (resize_ W n s) := by
  have k := resize_eq W n s h.1 hn
  unfold ResizeSays
  split
  · rwa [if_pos ‹_›] at k
  · rw [if_neg ‹_›] at k
    revert k; rcases newArray W (max 8 n) s.buf.mem s.rest with ⟨_ | p, x⟩
    · exact id
    · rintro ⟨i, e, k⟩; rw [e]; exact ⟨rfl, rfl, k, rfl, rfl, rfl, rfl⟩

theorem bufGet_law (s : St O S) (h : Good s.buf) (hn : 0 < s.buf.num) : TakeSays W s (bufGet_ W s) ∧ (bufGet_ W s).1.isSome = true := by
  have hs : ∀ r : Option O × St O S, TakeSays W s r → r.1.isSome = true := fun r k => by
    have hl := h.1.facts.1
    rw [k.1]; cases e : view s.buf with
    | nil => rw [e] at hl; simp at hl; omega
    | cons a l => rfl
  refine ⟨?_, hs _ ?_⟩ <;>
  · have f := h.1.facts
    unfold TakeSays Moved bufGet_
    by_cases c : s.buf.num < s.buf.cap / 4
    · have k := resize_eq W (s.buf.cap / 2) s h.1 (by omega)
      by_cases c8 : 8 < s.buf.cap
      · rw [if_neg (by omega)] at k
        rw [decide_eq_true (show 8 < s.buf.cap ∧ s.buf.num < s.buf.cap / 4 from ⟨c8, c⟩), if_pos c, if_pos rfl]
        revert k; rcases newArray W (max 8 (s.buf.cap / 2)) s.buf.mem s.rest with ⟨_ | p, x⟩
        · intro k; rw [k]; obtain ⟨t1, t2, t3⟩ := taken h.1 h.2 hn; exact ⟨t3, rfl, t1, t2, rfl, rfl⟩
        · rintro ⟨i, e, k⟩; rw [e]
          obtain ⟨t1, t2, t3⟩ := taken k (fun _ => by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]) hn
          exact ⟨t3, rfl, t1, t2, rfl, rfl⟩
      · have c0 : s.buf.cap = 8 := by have := f.2.2.2.2.1 (by omega); omega
        rw [if_pos (by omega)] at k
        rw [decide_eq_false (by omega), if_pos c, k]
        obtain ⟨t1, t2, t3⟩ := taken h.1 h.2 hn; exact ⟨t3, rfl, t1, t2, rfl, rfl⟩
    · rw [decide_eq_false (by omega), if_neg c]
      obtain ⟨t1, t2, t3⟩ := taken h.1 h.2 hn; exact ⟨t3, rfl, t1, t2, rfl, rfl⟩

theorem bufPut_law (x : O) (s : St O S) (h : Good s.buf) : AppendSays W x s (bufPut_ W x s) := by
  have f := h.1.facts
  unfold AppendSays bufPut_
  by_cases c : s.buf.num = s.buf.cap
  · have k := resize_eq W (s.buf.cap * 2) s h.1 (by omega)
    have hm : max 8 (s.buf.cap * 2) = if s.buf.cap = 0 then 8 else s.buf.cap * 2 := by
      split
      · omega
      · have := f.2.2.2.2.1 ‹_›; omega
    rw [if_neg (by omega), hm] at k
    dsimp only
    generalize (if s.buf.cap = 0 then 8 else s.buf.cap * 2) = n at hm k ⊢
    unfold Moved
    rw [if_pos c]
    revert k; rcases e : newArray W n s.buf.mem s.rest with ⟨_ | p, r⟩
    · intro k; rw [if_pos ⟨c, rfl⟩, k]; rfl
    · rintro ⟨i, e2, k⟩
      rw [if_neg (by simp), e2, decide_eq_true c]
      obtain ⟨t1, t2⟩ := added k (fun _ => by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]) (by dsimp only; omega) x
      exact ⟨rfl, rfl, t1, t2, rfl, rfl⟩
  · rw [if_neg (by rintro ⟨h, -⟩; exact c h), if_neg c]
    unfold Moved
    rw [decide_eq_false c]
    obtain ⟨t1, t2⟩ := added h.1 h.2 (by omega) x
    exact ⟨rfl, rfl, t1, t2, rfl, rfl⟩

theorem len_law {b : Buf O} (h : Good b) : b.num = (view b).length := h.1.facts.1
theorem isEmpty_law {s : St O S} (h : Good s.buf) : isEmpty_ s = (view s.buf).isEmpty := by
  unfold isEmpty_; rw [len_law h]; cases view s.buf <;> simp

theorem at_law (i : Nat) (s : St O S) (h : Good s.buf) (hi : i < s.buf.num) : at_ i s = (view s.buf)[i]? ∧ (at_ i s).isSome = true := by
  have f := h.1.facts
  have e : at_ i s = (view s.buf)[i]? := h.1.slot (by omega)
  exact ⟨e, by rw [e, List.getElem?_eq_getElem (by omega)]; rfl⟩

theorem drop_eq (b : Buf O) (l : List O) (h : Holds b l) : ∀ n k s, k + n = b.num → drop_ W b.items b.cap n ((b.get + k) % b.cap) s = (l.drop k).foldl (fun s x => W.eff (.decref x) s) s := by
  have f := h.facts
  intro n; induction n with
  | zero => intro k s e; rw [List.drop_of_length_le (by omega)]; rfl
  | succ n ih =>
    intro k s e
    have hk : k < l.length := by omega
    rw [drop_, h.slot (by omega), List.getElem?_eq_getElem hk, List.drop_eq_getElem_cons hk, List.foldl_cons, Nat.mod_add_mod, Nat.add_assoc, ih (k + 1) _ (by omega)]
theorem fini_law (s : St O S) (h : Good s.buf) : fini_ W s = dropped W s := by
  unfold fini_ dropped
  have f := h.1.facts
  have k := drop_eq W s.buf _ h.1 s.buf.num 0 { s with buf := Buf.zero } (by omega)
  have e : (s.buf.get + 0) % s.buf.cap = s.buf.get ∨ s.buf.num = 0 := by
    by_cases c : s.buf.cap = 0
    · right; omega
    · left; exact Nat.mod_eq_of_lt (f.2.2.2.2.1 c).1
  rcases e with e | e
  · rw [e] at k; dsimp only; rw [k]; rfl
  · have : view s.buf = [] := List.eq_nil_of_length_eq_zero (by omega)
    dsimp only; rw [e, this]; rfl

theorem dealloc_law (o : O) (s : St O S) (h : Good (W.eff (.untrack o) s).buf) : dealloc_ W o s =
    let t := dropped W (W.eff (.untrack o) s)
    W.eff (.decref (W.typeOf o)) (W.eff (.tpFree (W.typeOf o) o) (if t.weak = none then t else W.eff (.clearWeak o) t)) := by
  unfold dealloc_ clear_; dsimp only; rw [fini_law W _ h]
  cases e : (dropped W (W.eff (.untrack o) s)).weak <;> simp

theorem says_code {x : O} {s : St O S} {r : Int × St O S} (k : AppendSays W x s r) : r.1 = 0 ∨ r.1 = -1 := by
  unfold AppendSays at k; dsimp only at k
  generalize (if s.buf.cap = 0 then 8 else s.buf.cap * 2) = n at k
  split at k
  · right; rw [k]
  · left; exact k.1
theorem put_law (x : O) (b : Int) (t : O) (s : St O S) (h : Good s.buf) : PutSays W x s (put_ W x b t s) := by
  have key : ∀ s : St O S, Good s.buf → AppendSays W x s (if (match bufPut_ W x s with | (r, s) => ((if r < 0 then false else true), s)).1 then 0 else -1, (match bufPut_ W x s with | (r, s) => ((if r < 0 then false else true), s)).2) := by
    intro s h; have k := bufPut_law W x s h
    have v := says_code W k
    revert k v; rcases bufPut_ W x s with ⟨r, s'⟩; intro k v
    rcases v with v | v <;> dsimp only at v <;> subst v <;> exact k
  unfold PutSays put_
  by_cases w : s.waiting = true
  · rw [if_pos w, if_pos w]
    cases hu : W.unpark s.rest with
    | mk pm r =>
      obtain ⟨p, m⟩ := pm
      cases p with
      | none => simp only [handoff_]; exact key { s with waiting := m, rest := r } h
      | some p => simp only [handoff_]
  · rw [if_neg w, if_neg w]; exact key s h

theorem loop_law (hW : Kept W) (c : O) (b e : Int) : ∀ n s, Good s.buf → GetSays W c (b != 0) e n s (loop_ W c b e n s) := by
  intro n; induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s h
    unfold GetSays loop_ pass_
    have hl := len_law h
    by_cases v : view s.buf = []
    · rw [if_neg (fun h => h v), isEmpty_law h, v]
      by_cases hb : b = 0
      · subst hb; rfl
      · have hb' : (b != 0) = true := by simp [hb]
        have wait : ∀ (ns : Int) (s : St O S), Good s.buf → (match W.park true ns true s with
            | ((.ok, item), s) => fun r => r = some (item, s)
            | ((.timeout, _), s) => fun r => r = some (noItem W c s)
            | ((.again, _), s) => GetSays W c (b != 0) e n s
            | ((.intr, _), s) => fun r => if (W.pending s).1 < 0 then r = some (none, (W.pending s).2) else GetSays W c (b != 0) e n (W.pending s).2 r : Option (Option O × St O S) → Prop)
            (match W.park true ns true s with
            | ((.ok, item), s) => some (item, s)
            | ((.timeout, _), s) => some (emptyError_ W c s)
            | ((.intr, _), s) => match W.pending s with | (r, s) => if r < 0 then some (none, s) else loop_ W c b e n s
            | ((.again, _), s) => loop_ W c b e n s) := by
          intro ns s g
          have g := hW.2.1 true ns true s g
          revert g; generalize W.park true ns true s = a; obtain ⟨⟨st, item⟩, s1⟩ := a; intro g
          cases st
          · rfl
          · exact ih s1 g
          · rfl
          · have g2 := hW.2.2 s1 g
            dsimp only; split
            · rfl
            · exact ih _ g2
        have swap : ∀ (a : (Status × Option O) × St O S) (r : Option (Option O × St O S)), (match a with
            | ((.ok, item), s) => fun r => r = some (item, s)
            | ((.timeout, _), s) => fun r => r = some (noItem W c s)
            | ((.again, _), s) => GetSays W c (b != 0) e n s
            | ((.intr, _), s) => fun r => if (W.pending s).1 < 0 then r = some (none, (W.pending s).2) else GetSays W c (b != 0) e n (W.pending s).2 r : Option (Option O × St O S) → Prop) r →
            (match a with
            | ((.ok, item), s) => r = some (item, s)
            | ((.timeout, _), s) => r = some (noItem W c s)
            | ((.again, _), s) => GetSays W c (b != 0) e n s r
            | ((.intr, _), s) => if (W.pending s).1 < 0 then r = some (none, (W.pending s).2) else GetSays W c (b != 0) e n (W.pending s).2 r) := by
          rintro ⟨⟨st, item⟩, s1⟩ r h; cases st <;> exact h
        rw [if_neg (by rw [hb']; decide), if_neg hb]
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, if_false]
        by_cases he : e = 0
        · subst he
          simp only [ne_eq, not_true_eq_false, false_and, if_false, if_true]
          exact swap _ _ (wait (-1) { s with waiting := true } h)
        · rw [if_neg he, if_pos (show e ≠ 0 from he)]
          dsimp only
          by_cases hn : (W.deadlineGet e s.rest).1 < 0
          · rw [if_pos ⟨he, hn⟩, if_pos ⟨he, hn⟩]; rfl
          · rw [if_neg (fun k => hn k.2), if_neg (fun k => hn k.2)]
            exact swap _ _ (wait _ { s with rest := (W.deadlineGet e s.rest).2, waiting := true } h)
    · rw [if_pos v, isEmpty_law h]
      have : (view s.buf).isEmpty = false := by cases hv : view s.buf <;> simp_all
      rw [this]
      exact (bufGet_law W s h (by rw [hl]; exact Nat.pos_of_ne_zero fun z => v (List.eq_nil_of_length_eq_zero z))).1

theorem get_law (hW : Kept W) (n : Nat) (c : O) (b : Int) (t : O) (s : St O S) (h : Good s.buf) : CallSays W n c b t s (get_ W n c b t s) := by
  unfold CallSays get_
  split
  · rw [if_neg (by rintro ⟨h1, h2⟩; rcases ‹_ ∨ _› with h | h <;> simp_all)]; exact loop_law W hW c b 0 n s h
  · have hb : b ≠ 0 ∧ W.isNone t = false := by constructor <;> simp_all
    rw [if_pos (by simp [hb.1, hb.2])]
    have g := hW.1 t 1 s h
    revert g; rcases W.fromSeconds t 1 s with ⟨_ | d, s1⟩ <;> intro g
    · rfl
    · dsimp only; split
      · rfl
      · have hb' : (b != 0) = true := by simp [hb.1]
        rw [← hb']; exact loop_law W hW c b _ n _ g

theorem new_law (c : O) (s : St O S) : NewSays W c s (new_ W c s) := by
  unfold NewSays
  unfold new_; rcases W.alloc c 0 s with ⟨_ | o, s1⟩
  · rfl
  · have k := init_law W { s1 with weak := none }
    dsimp only; revert k; unfold InitSays init_; dsimp only
    rcases W.calloc 8 8 s1.rest with ⟨_ | p, x⟩
    · intro _; rfl
    · intro k; exact ⟨rfl, k⟩

theorem exec_law (m : O) (s : St O S) : ExecSays W m s (exec_ W m s) := by
  unfold ExecSays exec_ state_
  generalize W.newExc = f1; generalize W.addObject = f2; generalize W.fromSpec = f3; generalize W.addType = f4; generalize W.setEmpty = f5; generalize W.setType = f6
  rcases f1 _ _ none none s with ⟨_ | e, s1⟩
  · rfl
  · dsimp only; rcases f2 m "Empty" e _ with ⟨r, s2⟩
    dsimp only; split
    · rfl
    · rcases f3 m none s2 with ⟨_ | t, s3⟩ <;> rfl

/-! Calls in a row -/
theorem foldl_kept (h : ∀ x (s : St O S), (W.eff (.decref x) s).buf = s.buf ∧ (W.eff (.decref x) s).waiting = s.waiting) (l : List O) : ∀ s : St O S,
    (l.foldl (fun s x => W.eff (.decref x) s) s).buf = s.buf ∧ (l.foldl (fun s x => W.eff (.decref x) s) s).waiting = s.waiting := by
  induction l with
  | nil => intro s; exact ⟨rfl, rfl⟩
  | cons a l ih => intro s; have k := ih (W.eff (.decref a) s); rw [(h a s).1, (h a s).2] at k; exact k

theorem put_kept {x : O} {s : St O S} {r : Bool × St O S} (h : PutSays W x s r) (g : Good s.buf) (w : s.waiting = false) :
    Good r.2.buf ∧ r.2.waiting = false ∧ view r.2.buf = view s.buf ++ (if r.1 then [x] else []) := by
  unfold PutSays at h; rw [w] at h; dsimp only at h; rw [if_neg (by decide)] at h
  unfold AppendSays at h; dsimp only at h
  generalize (if s.buf.cap = 0 then 8 else s.buf.cap * 2) = n at h
  split at h
  · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    have : r.1 = false := by cases e : r.1 <;> simp_all
    rw [h2, this]; exact ⟨g, w, by simp⟩
  · have : r.1 = true := by cases e : r.1 <;> simp_all
    obtain ⟨-, h⟩ := h
    unfold Moved at h; rw [this]
    rcases (if decide (s.buf.num = s.buf.cap) = true then newArray W n s.buf.mem s.rest else (none, s.rest)) with ⟨p, y⟩
    obtain ⟨e, g', v, -⟩ := h
    exact ⟨g', by rw [e]; exact w, by rw [v]; rfl⟩

theorem getNowait_kept {c : O} {s : St O S} {r : Option (Option O × St O S)} (h : GetSays W c false 0 1 s r) (g : Good s.buf) (w : s.waiting = false) :
    ∃ q, r = some q ∧ Good q.2.buf ∧ q.2.waiting = false ∧ view s.buf = q.1.toList ++ view q.2.buf := by
  unfold GetSays at h
  by_cases v : view s.buf = []
  · rw [if_neg (fun h => h v), if_pos rfl] at h; exact ⟨_, h, g, w, by rw [v]; exact v.symm⟩
  · rw [if_pos v] at h; cases r with
    | none => exact h.elim
    | some q =>
      obtain ⟨h1, h⟩ := h
      unfold Moved at h
      refine ⟨q, rfl, ?_⟩
      rcases (if decide (8 < s.buf.cap ∧ s.buf.num < s.buf.cap / 4) = true then newArray W (max 8 (s.buf.cap / 2)) s.buf.mem s.rest else (none, s.rest)) with ⟨p, y⟩
      obtain ⟨e, g', v', -⟩ := h
      refine ⟨g', by rw [e]; exact w, ?_⟩
      rw [v', h1]; cases hv : view s.buf with
      | nil => exact absurd hv v
      | cons a l => rfl

end

theorem one_law {O S : Type} (W : World O S) (hW : Kept W) (hd : ∀ x (s : St O S), (W.eff (.decref x) s).buf = s.buf ∧ (W.eff (.decref x) s).waiting = s.waiting) (c n : O) (op : Op O) (s : St O S) (g : Good s.buf) (w : s.waiting = false) :
    let q := (fns : Fns O S).one W c n op s
    Good q.2.buf ∧ q.2.waiting = false ∧ q.1.2 ++ view q.2.buf = view s.buf ++ q.1.1 := by
  cases op with
  | put x b t => exact put_kept W (put_law W x b t s g) g w
  | putNowait x => exact put_kept W (put_law W x 0 n s g) g w
  | getNowait =>
    have k0 := get_law W hW 1 c 0 n s g; unfold CallSays at k0; rw [if_pos (.inl rfl)] at k0
    obtain ⟨⟨x, s1⟩, k1, k2, k3, k4⟩ := getNowait_kept W k0 g w
    have e : (fns : Fns O S).one W c n .getNowait s = (([], x.toList), s1) := by
      show (match get_ W 1 c 0 n s with | some (x, s) => (([], x.toList), s) | none => (([], []), s)) = _
      rw [show get_ W 1 c 0 n s = _ from k1]
    dsimp only; rw [e]
    exact ⟨k2, k3, by rw [List.append_nil]; exact k4.symm⟩
  | clear =>
    have e : (fns : Fns O S).one W c n .clear s = (([], view s.buf), dropped W s) := by
      show (([], view s.buf), fini_ W s) = _; rw [fini_law W s g]
    have f := foldl_kept W hd (view s.buf) { s with buf := Buf.zero }
    have b1 : (dropped W s).buf = Buf.zero := f.1
    dsimp only; rw [e]
    exact ⟨b1 ▸ good_zero.1, f.2.trans w, by dsimp only; rw [b1, good_zero.2]⟩

theorem law {O S : Type} : Law (fns : Fns O S) where
  state _ _ := rfl
  init := init_law
  at_ := at_law
  fini := fini_law
  resize := resize_law
  bufGet := bufGet_law
  bufPut := bufPut_law
  len _ h := len_law h
  isEmpty _ h := isEmpty_law h
  clear W s h := by show (0, fini_ W s) = _; rw [fini_law W s h]
  dealloc := dealloc_law
  new := new_law
  handoff W x p m s := by cases p <;> rfl
  put := put_law
  putNowait W n x s h := put_law W x 0 n s h
  emptyError _ _ _ := rfl
  get W n c b t s hW h := get_law W hW n c b t s h
  getNowait W n o c s hW h := by have k := get_law W hW n c 0 o s h; unfold CallSays at k; rw [if_pos (.inl rfl)] at k; exact k
  empty s h := by show (if isEmpty_ s then (1 : Int) else 0) = _; rw [isEmpty_law h]; cases view s.buf <;> simp
  qsize s h := by show ((s.buf.num : Nat) : Int) = _; rw [len_law h]
  sizeof s := by show 72 + (s.buf.cap : Int) * 8 = _; omega
  exec := exec_law
  pyInit _ _ := rfl
  order W c n ops s hd hW g w := by
    induction ops generalizing s with
    | nil => exact ⟨by simp [Fns.run], g, w⟩
    | cons op ops ih =>
      have k := one_law W hW hd c n op s g w
      have q := ih ((fns : Fns O S).one W c n op s).2 k.1 k.2.1
      refine ⟨?_, q.2.1, q.2.2⟩
      have e := q.1
      show ((fns : Fns O S).one W c n op s).1.2 ++ ((fns : Fns O S).run W c n ops (fns.one W c n op s).2).1.2 ++ view ((fns : Fns O S).run W c n ops (fns.one W c n op s).2).2.buf = _ ++ (((fns : Fns O S).one W c n op s).1.1 ++ ((fns : Fns O S).run W c n ops (fns.one W c n op s).2).1.1)
      
      rw [List.append_assoc, e, ← List.append_assoc, k.2.2, List.append_assoc]

/-- Several threads -/
theorem threads : Threads := by
  intro O R _ V B cls n events s h1 h2 h3 h4 h5
  have main : ∀ (events : List (Event O)) (s : St O (Lot O R)), Good s.buf → s.rest.got.map (·.2) ++ view s.buf = s.rest.kept → (s.rest.line ≠ [] → view s.buf = [] ∧ s.waiting = true) →
      let e := events.foldl (happen steps (lotWorld V B) cls n) s
      Good e.buf ∧ e.rest.got.map (·.2) ++ view e.buf = e.rest.kept ∧ (e.rest.line ≠ [] → view e.buf = [] ∧ e.waiting = true) := by
    intro events
    induction events with
    | nil => intro s a b c; exact ⟨a, b, c⟩
    | cons ev events ih =>
      intro s a b c
      have array : ∀ m p (r : Lot O R), (newArray (lotWorld V B) m p r).2.got = r.got ∧ (newArray (lotWorld V B) m p r).2.kept = r.kept ∧ (newArray (lotWorld V B) m p r).2.line = r.line := by
        intro m p r
        have c : (lotWorld V B).calloc m 8 r = ((V.calloc m 8 r.rest).1, { r with rest := (V.calloc m 8 r.rest).2 }) := rfl
        unfold newArray; rw [c]; cases (V.calloc m 8 r.rest).1 <;> exact ⟨rfl, rfl, rfl⟩
      have moved : ∀ {ch m l} {s r : St O (Lot O R)}, Moved (lotWorld V B) ch m s l r → Good r.buf ∧ view r.buf = l ∧ r.waiting = s.waiting ∧ r.rest.got = s.rest.got ∧ r.rest.kept = s.rest.kept ∧ r.rest.line = s.rest.line := by
        intro ch m l s r h
        unfold Moved at h
        cases ch
        · obtain ⟨e, g, v, -⟩ := h; exact ⟨g, v, by rw [e], by rw [e], by rw [e], by rw [e]⟩
        · have k := array m s.buf.mem s.rest
          rw [if_pos rfl] at h; revert h k
          rcases newArray (lotWorld V B) m s.buf.mem s.rest with ⟨p, y⟩
          rintro ⟨e, g, v, -⟩ ⟨k1, k2, k3⟩; exact ⟨g, v, by rw [e], by rw [e]; exact k1, by rw [e]; exact k2, by rw [e]; exact k3⟩
      have keeps : ∀ (x : O) (s : St O (Lot O R)) (r : Bool × St O (Lot O R)), AppendSays (lotWorld V B) x s (if r.1 then 0 else -1, r.2) → Good s.buf → s.rest.got.map (·.2) ++ view s.buf = s.rest.kept → s.rest.line = [] →
          let e := if r.1 then { r.2 with rest := { r.2.rest with kept := r.2.rest.kept ++ [x] } } else r.2
          Good e.buf ∧ e.rest.got.map (·.2) ++ view e.buf = e.rest.kept ∧ e.rest.line = [] := by
        intro x s r h g b l
        unfold AppendSays at h; dsimp only at h
        generalize (if s.buf.cap = 0 then 8 else s.buf.cap * 2) = n at h
        split at h
        · have h1' := congrArg Prod.fst h; have h2' := congrArg Prod.snd h
          dsimp only at h1' h2'
          have : r.1 = false := by cases e : r.1 <;> simp_all
          have k := array n s.buf.mem s.rest
          rw [this, h2']; exact ⟨g, by dsimp only; rw [if_neg (by decide)]; dsimp only; rw [k.1, k.2.1]; exact b, by dsimp only; rw [if_neg (by decide)]; dsimp only; rw [k.2.2]; exact l⟩
        · have : r.1 = true := by cases e : r.1 <;> simp_all
          obtain ⟨m1, m2, m3, m4, m5, m6⟩ := moved h.2
          rw [this]; exact ⟨m1, by dsimp only; rw [if_pos rfl]; dsimp only; rw [m2, m4, m5, ← List.append_assoc, b], by dsimp only; rw [if_pos rfl]; dsimp only; rw [m6]; exact l⟩
      rw [List.foldl_cons]
      have st : let e := happen steps (lotWorld V B) cls n s ev
          Good e.buf ∧ e.rest.got.map (·.2) ++ view e.buf = e.rest.kept ∧ (e.rest.line ≠ [] → view e.buf = [] ∧ e.waiting = true) := by
        cases ev with
        | others b' => exact ⟨a, b, c⟩
        | leaves t => exact ⟨a, b, fun h => c (fun h' => h (by show s.rest.line.erase t = []; rw [h']; rfl))⟩
        | put x =>
          dsimp only [happen, steps]
          have k := put_law (lotWorld V B) x 1 n s a
          revert k; generalize put_ (lotWorld V B) x 1 n s = r; obtain ⟨ok, sr⟩ := r; intro k
          unfold PutSays at k
          by_cases w : s.waiting = true
          · rw [w, if_pos rfl] at k
            cases hl : s.rest.line with
            | nil =>
              have u : (lotWorld V B).unpark s.rest = ((none, false), s.rest) := by show (match s.rest.line with | [] => _ | t :: l => _) = _; rw [hl]
              rw [u] at k
              have k := keeps x _ (ok, sr) k a b hl
              exact ⟨k.1, k.2.1, fun h => absurd k.2.2 h⟩
            | cons t l =>
              have u : (lotWorld V B).unpark s.rest = ((some t, !l.isEmpty || s.rest.others), { s.rest with line := l }) := by show (match s.rest.line with | [] => _ | t :: l => _) = _; rw [hl]
              rw [u] at k
              have v := c (by rw [hl]; simp)
              dsimp only at k; rw [k]
              refine ⟨a, ?_, fun h => ⟨v.1, ?_⟩⟩
              · show (s.rest.got ++ [(t, x)]).map (·.2) ++ view s.buf = s.rest.kept ++ [x]
                rw [v.1, List.append_nil, List.map_append, ← b, v.1, List.append_nil]; rfl
              · show (!l.isEmpty || s.rest.others) = true
                have : l ≠ [] := h
                cases l <;> simp_all
          · rw [if_neg w] at k
            have hl : s.rest.line = [] := by by_cases h : s.rest.line = []; exact h; exact absurd (c h).2 w
            have k := keeps x _ (ok, sr) k a b hl
            exact ⟨k.1, k.2.1, fun h => absurd k.2.2 h⟩
        | pass t bl e =>
          dsimp only [happen, steps]
          by_cases ht : t ∈ s.rest.line
          · simp only [ht, if_true]; exact ⟨a, b, c⟩
          simp only [ht, if_false]
          unfold pass_
          have hl := len_law a
          by_cases v : view s.buf = []
          · rw [isEmpty_law a, v]
            simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, if_false]
            by_cases hb : bl = 0
            · simp only [hb, if_true]; exact ⟨a, b, c⟩
            · simp only [hb, if_false]
              by_cases he : e = 0
              · simp only [he, ne_eq, not_true_eq_false, if_false, false_and]; exact ⟨a, b, fun _ => ⟨v, trivial⟩⟩
              · have d : (lotWorld V B).deadlineGet e s.rest = ((V.deadlineGet e s.rest.rest).1, { s.rest with rest := (V.deadlineGet e s.rest.rest).2 }) := rfl
                simp only [he, ne_eq, not_false_eq_true, if_true, true_and, d]
                by_cases hn : (V.deadlineGet e s.rest.rest).1 < 0
                · simp only [hn, if_true]; exact ⟨a, b, c⟩
                · simp only [hn, if_false]; exact ⟨a, b, fun _ => ⟨v, trivial⟩⟩
          · have l0 : s.rest.line = [] := by by_cases h : s.rest.line = []; exact h; exact absurd (c h).1 v
            have e1 : (view s.buf).isEmpty = false := by cases hv : view s.buf <;> simp_all
            rw [isEmpty_law a, e1]
            have k := (bufGet_law (lotWorld V B) s a (by rw [hl]; exact Nat.pos_of_ne_zero fun z => v (List.eq_nil_of_length_eq_zero z))).1
            revert k; rcases bufGet_ (lotWorld V B) s with ⟨y, s1⟩; rintro ⟨k1, k2⟩
            obtain ⟨m1, m2, m3, m4, m5, m6⟩ := moved k2
            dsimp only at k1 m1 m2 m3 m4 m5 m6
            cases hv : view s.buf with
            | nil => exact absurd hv v
            | cons z zs =>
              rw [hv] at k1 m2 b
              subst k1
              refine ⟨m1, ?_, fun h => absurd (m6.trans l0) h⟩
              show (s1.rest.got ++ [(t, z)]).map (·.2) ++ view s1.buf = s1.rest.kept
              rw [m2, m4, m5, ← b]; simp
      exact ih _ st.1 st.2.1 st.2.2
  have k := main events s h1 (by rw [h4, h2, h5]; rfl) (fun h => absurd h3 h)
  refine ⟨k.1, k.2.1, k.2.2, fun x t l hl => ?_⟩
  dsimp only at k hl
  generalize events.foldl (happen steps (lotWorld V B) cls n) s = e at k hl ⊢
  have w := (k.2.2 (by rw [hl]; simp)).2
  have u : (lotWorld V B).unpark e.rest = ((some t, !l.isEmpty || e.rest.others), { e.rest with line := l }) := by show (match e.rest.line with | [] => _ | t :: l => _) = _; rw [hl]
  have p := put_law (lotWorld V B) x 1 n e k.1
  unfold PutSays at p; rw [if_pos w, u] at p; dsimp only at p
  have e1 : happen steps (lotWorld V B) cls n e (.put x) = (match put_ (lotWorld V B) x 1 n e with | (ok, s) => if ok then { s with rest := { s.rest with kept := s.rest.kept ++ [x] } } else s) := rfl
  rw [e1, p]; exact ⟨rfl, rfl⟩

end PyLean.CoreLibs.Qsm
