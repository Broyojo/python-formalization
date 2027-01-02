import PyLean.CoreLibs.Tmf.Laws

/-! The small functions of _thread follow their laws. -/

namespace PyLean.CoreLibs.Tmf
variable {S : Type}

theorem bit (n : Nat) : decide (n &&& (1 <<< 11) ≠ 0) = n.testBit 11 := by
  have e : n &&& (1 <<< 11) = if n.testBit 11 then 2 ^ 11 else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show (1 <<< 11) = 2 ^ 11 from rfl, Nat.testBit_and, Nat.testBit_two_pow]
    by_cases h : 11 = i
    · subst h; cases n.testBit 11 <;> decide
    · have e : (2 ^ 11).testBit i = false := by rw [Nat.testBit_two_pow]; simp [h]
      cases n.testBit 11 <;> simp [h, e]
  rw [e]; cases n.testBit 11 <;> simp
/-- The sign of an answer is all that counts. -/
def sign (r : Int × S) : Int × S := if r.1 < 0 then (-1, r.2) else (0, r.2)
theorem sign_lt (r : Int × S) : (sign r).1 < 0 ↔ r.1 < 0 := by unfold sign; split <;> simp_all
theorem sign_snd (r : Int × S) : (sign r).2 = r.2 := by unfold sign; split <;> rfl
theorem ident_eq (W : World S) (file : Obj) (s : S) : writeIdent W file s = sign (nameless W file s) := by
  obtain ⟨int, obj, parse, find, act, flags, count, main, mt⟩ := W
  unfold writeIdent nameless sign
  dsimp only
  by_cases h : (obj (.format (obj .myIdent s).1) (obj .myIdent s).2).1 = 0 <;> simp [h]
theorem rest_eq (W : World S) (file type value tb : Obj) (s : S) : writeRest W file type value tb s =
    steps [W.int (.writeText ":\n" file), fun s => (0, W.act (.display file type value tb) s), W.int (.flush file)] s := by
  obtain ⟨int, obj, parse, find, act, flags, count, main, mt⟩ := W
  unfold writeRest steps steps steps steps
  rfl
theorem file_eq (W : World S) (file type value tb thread : Obj) (s : S) : hookFile W file type value tb thread s = Report W file type value tb thread s := by
  obtain ⟨int, obj, parse, find, act, flags, count, main, mt⟩ := W
  unfold hookFile Report
  simp only [rest_eq, ident_eq]
  conv => rhs; unfold steps
  generalize int (.writeText "Exception in thread " file) s = a
  obtain ⟨r, s⟩ := a
  dsimp only
  split
  · rfl
  · conv => rhs; unfold steps
    have key : ∀ q : Int × S, (if (sign q).1 < 0 then ((-1 : Int), (sign q).2) else steps [int (.writeText ":\n" file), fun s => (0, act (.display file type value tb) s), int (.flush file)] (sign q).2) =
        if q.1 < 0 then (-1, q.2) else steps [int (.writeText ":\n" file), fun s => (0, act (.display file type value tb) s), int (.flush file)] q.2 := by
      intro q; simp only [sign_lt, sign_snd]
    unfold named
    by_cases t : thread = 1
    · subst t
      simp only [NONE, ne_eq, not_true_eq_false, if_false, show ¬ (0 : Int) < 0 by decide, if_true]
      exact key _
    · simp only [NONE, ne_eq, t, not_false_eq_true, if_true, if_false]
      generalize find (.optionalAttr thread "name") s = b
      obtain ⟨⟨r, name⟩, s⟩ := b
      dsimp only
      by_cases c : r < 0
      · simp [c]
      · simp only [c, if_false]
        by_cases n : name = 0
        · simp only [n, not_true_eq_false, if_false, if_true]; exact key _
        · simp only [n, not_false_eq_true, if_true, if_false]; exact key _
theorem small (f : Nat) (g : 1 < f) : ¬ (f = 0 ∨ f = 1) ∧ ¬ f ≤ 1 := by omega
theorem tiny (f : Nat) (g : ¬ 1 < f) : f = 0 ∨ f = 1 := by omega
theorem big (f : Nat) (z : ¬ f = 0) (o : ¬ f = 1) : ¬ f ≤ 1 := by omega
theorem hook_eq (W : World S) (right : Bool) (t v b th : Obj) (s : S) : excepthook W right t v b th s =
    let a := target W th s
    let r := Report W a.1 t v b th a.2
    if right = false then (0, W.act (.raise "TypeError" "_thread.excepthook argument type must be ExceptHookArgs") s)
    else if t = 2 then (1, s)
    else if a.1 ≤ 1 then a
    else (if r.1 < 0 then 0 else 1, r.2) := by
  obtain ⟨int, obj, parse, find, act, flags, count, main, mt⟩ := W
  have w : ∀ f s, hookWith (⟨int, obj, parse, find, act, flags, count, main, mt⟩ : World S) f t v b th s = (if (Report (⟨int, obj, parse, find, act, flags, count, main, mt⟩ : World S) f t v b th s).1 < 0 then 0 else 1, (Report (⟨int, obj, parse, find, act, flags, count, main, mt⟩ : World S) f t v b th s).2) := by
    intro f s; unfold hookWith; rw [file_eq]; dsimp only; split <;> rfl
  unfold excepthook target
  simp only [w, NONE, SYSTEM_EXIT]
  cases right with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Bool.true_eq_false]
    by_cases e : t = 2
    · simp [e]
    · simp only [e, if_false]
      generalize find .stderr s = a
      obtain ⟨⟨r, f⟩, s⟩ := a
      dsimp only
      by_cases c : r < 0
      · simp [c]
      · simp only [c, if_false]
        by_cases g : 1 < f
        · rw [if_neg (small f g).1, if_pos g, if_neg (small f g).2]
        · rw [if_pos (tiny f g), if_neg g]
          by_cases h : th = 1
          · simp [h]
          · simp only [h, if_false]
            generalize obj (.attr th "_stderr") s = q
            obtain ⟨f, s⟩ := q
            dsimp only
            by_cases z : f = 0
            · simp [z]
            · by_cases o : f = 1
              · simp [o]
              · rw [if_neg z, if_neg o, if_neg (big f z o)]
theorem law : Law (fns : Fns S) where
  state _ _ _ := rfl
  byCls W c s := by
    show getStateByCls W c s = _
    unfold getStateByCls getState
    dsimp only
    split
    · rename_i h; exact Prod.ext h.symm rfl
    · rfl
  daemon W s := by
    show daemonAllowed W s = _
    unfold daemonAllowed
    rw [← bit]; split <;> rename_i h
    · rw [decide_eq_true h]
    · rw [decide_eq_false h]
  exit _ _ := rfl
  interrupt W s := by
    show interruptMain W s = _
    unfold interruptMain
    generalize W.parse (.parse "|i:signum") s = a
    obtain ⟨_ | _ | n, s⟩ := a
    · rfl
    · by_cases h : (W.int (.interrupt 2) s).1 = 0
      · simp only [Option.getD, h, ne_eq, not_true_eq_false, if_false, if_true, reduceCtorEq]; rfl
      · simp only [Option.getD, h, ne_eq, not_false_eq_true, if_false, if_true, reduceCtorEq]
    · by_cases h : (W.int (.interrupt n) s).1 = 0
      · simp only [Option.getD, h, ne_eq, not_true_eq_false, if_false, if_true, reduceCtorEq]; rfl
      · simp only [Option.getD, h, ne_eq, not_false_eq_true, if_false, if_true, reduceCtorEq]
  lock _ _ _ := rfl
  ident _ _ := rfl
  native _ _ := rfl
  count _ _ := rfl
  stack W s := by
    show stackSize W s = _
    unfold stackSize
    have e : MIN_SIZE = 53248 := by decide
    have e2 : ("size must be at least " ++ toString MIN_SIZE ++ " bytes" : String) = "size must be at least 53248 bytes" := by decide +kernel
    have go : ∀ (n : Int) (s : S), (if n ≠ 0 ∧ n < MIN_SIZE then ((0 : Obj), W.act (.raise "ValueError" s!"size must be at least {MIN_SIZE} bytes") s)
        else
          let b := W.int .getStack s
          let c := W.int (.setStack n) b.2
          if c.1 = -1 then (0, W.act (.raise "ValueError" s!"size not valid: {n} bytes") c.2)
          else if c.1 = -2 then (0, W.act (.raise "RuntimeError" "setting stack size not supported") c.2)
          else W.obj (.ofInt b.1) c.2) =
        (let b := W.int .getStack s
         let c := W.int (.setStack n) b.2
         if n < 53248 ∧ n ≠ 0 then (0, W.act (.raise "ValueError" "size must be at least 53248 bytes") s)
         else if c.1 = -1 then (0, W.act (.raise "ValueError" s!"size not valid: {n} bytes") c.2)
         else if c.1 = -2 then (0, W.act (.raise "RuntimeError" "setting stack size not supported") c.2)
         else W.obj (.ofInt b.1) c.2) := by
      intro n s
      by_cases h : n ≠ 0 ∧ n < 53248
      · rw [if_pos (by rw [e]; exact h)]; dsimp only; rw [if_pos ⟨h.2, h.1⟩]
        exact congrArg (fun t => ((0 : Nat), W.act (.raise "ValueError" t) s)) e2
      · rw [if_neg (by rw [e]; exact h)]; dsimp only; rw [if_neg (show ¬ (n < 53248 ∧ n ≠ 0) from fun g => h ⟨g.2, g.1⟩)]
    generalize W.parse (.parse "|n:stack_size") s = a
    obtain ⟨_ | _ | n, s⟩ := a
    · rfl
    · exact go 0 s
    · exact go n s
  isMain _ _ := rfl
  mainIdent _ _ := rfl
  file := file_eq
  hook := hook_eq

end PyLean.CoreLibs.Tmf
