import PyLean.CoreLibs.ValMod.UqProxy

/-! # `wait` and `as_completed` of concurrent.futures, `KqueueSelector.select` and `_args_from_interpreter_flags` on actual values -/

namespace PyLean.CoreLibs.ValMod.Pool

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

/-! ## `Lib/concurrent/futures/_base.py`: futures are numbers -/

inductive Kind | result | exception | cancelled
deriving DecidableEq
/-- What `repr` of an object gives: a text, or an exception with its text. -/
inductive Rep | text (r : T) | raises (cls : String) (msg : T)
deriving DecidableEq
/-- `return_when`: FIRST_COMPLETED, FIRST_EXCEPTION, ALL_COMPLETED, the private `_AS_COMPLETED` of `as_completed`; `other r` is any object
that is none of these texts and no tuple, `tuple rs` a tuple with these reprs of its items. -/
inductive Mode | one | failure | all | priv | other (r : Rep) | tuple (rs : List Rep)
deriving DecidableEq
def Mode.known : Mode → Bool | .other _ | .tuple _ => false | _ => true
/-- `raise ValueError("Invalid return condition: %r" % return_when)` (`:167`): `%` takes a tuple as its arguments. -/
def invalid : Mode → V
  | .other (.text r) => .exc "ValueError" [.str (cs "Invalid return condition: " ++ r)]
  | .other (.raises c m) => .exc c [.str m]
  | .tuple [] => .exc "TypeError" [.str (cs "not enough arguments for format string (got 0)")]
  | .tuple (.raises c m :: _) => .exc c [.str m]
  | .tuple [.text r] => .exc "ValueError" [.str (cs "Invalid return condition: " ++ r)]
  | .tuple (.text _ :: _ :: rs) => .exc "TypeError"
    [.str (cs ("not all arguments converted during string formatting (required 1, got " ++ toString (rs.length + 2) ++ ")"))]
  | _ => .none
/-- The state when the call begins: `done f` for CANCELLED_AND_NOTIFIED and FINISHED, `failed f` if
`not f.cancelled() and f.exception() is not None` -/
structure St where
  done : Nat → Bool
  failed : Nat → Bool

/-- The waiter (`:53-133`, made in `:149-168`): the futures that call it, up to the one that sets the event, and the others.
`pending` is `num_pending_calls`. -/
def consume (mode : Mode) : (pending : Int) → List (Nat × Kind) → List (Nat × Kind) × List (Nat × Kind)
  | _, [] => ([], [])
  | pending, (f, k) :: r =>
    if mode = .one ∨ mode = .priv then ([(f, k)], r)
    else if mode = .failure ∧ k = .exception then ([(f, k)], r)
    else if pending - 1 = 0 then ([(f, k)], r)
    else let x := consume mode (pending - 1) r; ((f, k) :: x.1, x.2)

/-- `wait(fs, timeout, return_when)` (`:257-306`). `later` are the futures that complete, in this order,
after the locks are released and before the timeout; `race` of them do so after the event is set and before
the waiter is taken away. The sets are lists without an order. -/
def waitF (s : St) (fs0 : List Nat) (mode : Mode) (later : List (Nat × Kind)) (race : Nat) : Except V (List Nat × List Nat) :=
  let fs := fs0.eraseDups
  let done := fs.filter s.done
  let notDone := fs.filter fun f => !done.contains f
  if mode = .one ∧ done ≠ [] then .ok (done, notDone)
  else if mode = .failure ∧ done ≠ [] ∧ done.any s.failed = true then .ok (done, notDone)
  else if done.length = fs.length then .ok (done, notDone)
  else if mode.known = false then .error (invalid mode)
  else
      let x := consume mode (fs.countP fun f => !s.done f) later
      let finished := (x.1 ++ x.2.take race).map Prod.fst
      let done := done ++ finished.filter fun f => !done.contains f
      .ok (done, fs.filter fun f => !done.contains f)

/-- `f` is complete when the futures `l` have completed. -/
def Complete (s : St) (l : List (Nat × Kind)) (f : Nat) : Prop := s.done f = true ∨ f ∈ l.map Prod.fst
/-- What `return_when` asks for: all futures are complete, or one is, or one is with an exception; `_AS_COMPLETED` asks for one that
completes during the call. -/
def Enough (s : St) (fs0 : List Nat) (mode : Mode) (l : List (Nat × Kind)) : Prop :=
  (∀ f ∈ fs0, Complete s l f) ∨ (mode = .one ∧ ∃ f ∈ fs0, Complete s l f) ∨
  (mode = .failure ∧ ∃ f ∈ fs0, (s.done f = true ∧ s.failed f = true) ∨ (f, Kind.exception) ∈ l) ∨
  (mode = .priv ∧ ∃ f ∈ fs0, f ∈ l.map Prod.fst)
/-- **`wait(fs, timeout, return_when)`**, if each future completes once: `done` has the futures that are
complete when it returns, `not_done` the others, each once. It returns at once if there is enough; else when
there is enough for the first time, with those that complete until the waiter is gone; else, at the timeout,
with all that did. Another `return_when` is an error, unless all futures are complete: ValueError with its repr, or the exception of the repr;
for a tuple this holds of its one item, and TypeError if it has none or more than one. -/
def WaitSpec (F : St → List Nat → Mode → List (Nat × Kind) → Nat → Except V (List Nat × List Nat)) : Prop :=
  ∀ s fs0 mode later race, (later.map Prod.fst).Nodup → (∀ p ∈ later, p.1 ∈ fs0 ∧ s.done p.1 = false) →
    ((∃ f ∈ fs0, s.done f = false) →
      (∀ r, mode = .other (.text r) ∨ mode = .tuple [.text r] → F s fs0 mode later race = .error (.exc "ValueError" [.str (cs "Invalid return condition: " ++ r)])) ∧
      (∀ c m, mode = .other (.raises c m) ∨ (∃ rs, mode = .tuple (.raises c m :: rs)) → F s fs0 mode later race = .error (.exc c [.str m])) ∧
      (mode = .tuple [] → F s fs0 mode later race = .error (.exc "TypeError" [.str (cs "not enough arguments for format string (got 0)")])) ∧
      (∀ r x rs, mode = .tuple (.text r :: x :: rs) →
        F s fs0 mode later race = .error (.exc "TypeError"
          [.str (cs ("not all arguments converted during string formatting (required 1, got " ++ toString (rs.length + 2) ++ ")"))]))) ∧
    (mode ∈ [.one, .failure, .all, .priv] ∨ (∀ f ∈ fs0, s.done f = true) → ∃ n D N, F s fs0 mode later race = .ok (D, N) ∧ D.Nodup ∧ N.Nodup ∧
      (∀ f, f ∈ D ↔ f ∈ fs0 ∧ Complete s (later.take n) f) ∧ (∀ f, f ∈ N ↔ f ∈ fs0 ∧ ¬Complete s (later.take n) f) ∧
      (Enough s fs0 mode [] → n = 0) ∧
      (∀ m, 0 < m → m ≤ later.length → Enough s fs0 mode (later.take m) → (∀ k, k < m → ¬Enough s fs0 mode (later.take k)) → n = min (m + race) later.length) ∧
      ((∀ k, k ≤ later.length → ¬Enough s fs0 mode (later.take k)) → n = later.length))

/-- The futures that are not complete, each once -/
def openF (s : St) (fs0 : List Nat) (l : List Nat) : List Nat := fs0.eraseDups.filter fun f => !s.done f && !l.contains f
theorem mem_openF {s : St} {fs0 l : List Nat} {f : Nat} : f ∈ openF s fs0 l ↔ f ∈ fs0 ∧ s.done f = false ∧ f ∉ l := by
  unfold openF; simp [List.mem_eraseDups]
theorem nodup_eraseDups (l : List Nat) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups], ih _ ?_ _ rfl⟩
      subst h; have := List.length_filter_le (fun b => !b == a) l; simp at this ⊢; omega
theorem openF_step {s : St} {fs0 l : List Nat} {f : Nat} (h : f ∈ openF s fs0 l) : (openF s fs0 (l ++ [f])).length + 1 = (openF s fs0 l).length := by
  have hn : (openF s fs0 l).Nodup := (nodup_eraseDups fs0).filter _
  have : openF s fs0 (l ++ [f]) = (openF s fs0 l).erase f := by
    rw [hn.erase_eq_filter]; unfold openF; rw [List.filter_filter]
    apply List.filter_congr; intro x _
    by_cases e : x = f <;> simp [e, Bool.and_comm]
  rw [this, List.length_erase_of_mem h]
  have := List.length_pos_of_mem h; omega
theorem all_complete {s : St} {fs0 : List Nat} {l : List (Nat × Kind)} : (∀ f ∈ fs0, Complete s l f) ↔ (openF s fs0 (l.map Prod.fst)).length = 0 := by
  rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  simp only [mem_openF, Complete]
  constructor
  · rintro h f ⟨h1, h2, h3⟩; rcases h f h1 with h | h
    · rw [h] at h2; cases h2
    · exact h3 h
  · intro h f h1
    cases hd : s.done f with
    | true => exact .inl rfl
    | false => exact .inr (Classical.byContradiction fun h3 => h f ⟨h1, hd, h3⟩)

theorem consume_spec (s : St) (fs0 : List Nat) (mode : Mode) : ∀ (later pre : List (Nat × Kind)) (p : Int),
    p = (openF s fs0 (pre.map Prod.fst)).length → ((pre ++ later).map Prod.fst).Nodup →
    (∀ x ∈ later, x.1 ∈ fs0 ∧ s.done x.1 = false) → ¬Enough s fs0 mode pre →
    (∃ m, 0 < m ∧ m ≤ later.length ∧ Enough s fs0 mode (pre ++ later.take m) ∧ (∀ k, k < m → ¬Enough s fs0 mode (pre ++ later.take k)) ∧
      consume mode p later = (later.take m, later.drop m)) ∨
    ((∀ k, k ≤ later.length → ¬Enough s fs0 mode (pre ++ later.take k)) ∧ consume mode p later = (later, []))
  | [], pre, p, _, _, _, hE => .inr ⟨fun k _ => by simpa using hE, rfl⟩
  | (f, k) :: r, pre, p, hp, hn, hl, hE => by
    obtain ⟨hg, hd⟩ := hl (f, k) (by simp)
    dsimp only at hg hd
    have hf : f ∉ pre.map Prod.fst := by
      intro h; rw [List.map_append, List.nodup_append] at hn; exact hn.2.2 f h f (by simp) rfl
    have ho : f ∈ openF s fs0 (pre.map Prod.fst) := mem_openF.2 ⟨hg, hd, hf⟩
    have hstep := openF_step ho
    have hmap : (pre ++ [(f, k)]).map Prod.fst = pre.map Prod.fst ++ [f] := by simp
    have hset : Enough s fs0 mode (pre ++ [(f, k)]) ↔ (mode = .one ∨ mode = .priv) ∨ (mode = .failure ∧ k = .exception) ∨ p - 1 = 0 := by
      have h0 : (p - 1 = 0) ↔ ∀ f' ∈ fs0, Complete s (pre ++ [(f, k)]) f' := by rw [all_complete, hmap]; omega
      rw [h0]; unfold Enough
      constructor
      · rintro (h | ⟨h, _⟩ | ⟨h, g, hg2, h2⟩ | ⟨h, _⟩)
        · exact .inr (.inr h)
        · exact .inl (.inl h)
        · rcases h2 with h2 | h2
          · exact absurd (.inr (.inr (.inl ⟨h, g, hg2, .inl h2⟩))) hE
          · rcases List.mem_append.1 h2 with h2 | h2
            · exact absurd (.inr (.inr (.inl ⟨h, g, hg2, .inr h2⟩))) hE
            · simp at h2; exact .inr (.inl ⟨h, h2.2.symm⟩)
        · exact .inl (.inr h)
      · rintro ((h | h) | ⟨h, rfl⟩ | h)
        · exact .inr (.inl ⟨h, f, hg, .inr (by simp)⟩)
        · exact .inr (.inr (.inr ⟨h, f, hg, by simp⟩))
        · exact .inr (.inr (.inl ⟨h, f, hg, .inr (by simp)⟩))
        · exact .inl h
    by_cases hs : (mode = .one ∨ mode = .priv) ∨ (mode = .failure ∧ k = .exception) ∨ p - 1 = 0
    · refine .inl ⟨1, by omega, by simp, by simpa using hset.2 hs, fun j hj => ?_, ?_⟩
      · obtain rfl : j = 0 := by omega
        simpa using hE
      · unfold consume
        rcases hs with h | h | h
        · rw [if_pos h]; rfl
        · rw [if_neg (by rw [h.1]; decide), if_pos h]; rfl
        · split
          · rfl
          · split
            · rfl
            · rfl
    · have hE2 := fun h => hs (hset.1 h)
      have hc : consume mode p ((f, k) :: r) = ((f, k) :: (consume mode (p - 1) r).1, (consume mode (p - 1) r).2) := by
        simp only [not_or] at hs
        conv => lhs; unfold consume
        rw [if_neg (not_or.2 hs.1), if_neg hs.2.1, if_neg hs.2.2]
      have ih := consume_spec s fs0 mode r (pre ++ [(f, k)]) (p - 1) (by rw [hmap]; omega) (by simpa using hn) (fun x hx => hl x (by simp [hx])) hE2
      simp only [List.append_assoc, List.singleton_append] at ih
      rw [hc]
      rcases ih with ⟨m, h1, h2, h3, h4, h5⟩ | ⟨h4, h5⟩
      · refine .inl ⟨m + 1, by omega, by simpa using h2, by simpa using h3, fun j hj => ?_, by rw [h5]; rfl⟩
        cases j with
        | zero => simpa using hE
        | succ j => simpa using h4 j (by omega)
      · refine .inr ⟨fun j hj => ?_, by rw [h5]⟩
        cases j with
        | zero => simpa using hE
        | succ j => simpa using h4 j (by simpa using hj)

theorem wait_spec : WaitSpec waitF := by
  intro s fs0 mode later race hn hl
  have hmem : ∀ f, f ∈ fs0.eraseDups ↔ f ∈ fs0 := fun f => List.mem_eraseDups
  have hD0 : ∀ f, f ∈ fs0.eraseDups.filter s.done ↔ f ∈ fs0 ∧ s.done f = true := fun f => by rw [List.mem_filter, hmem]
  have hall : (fs0.eraseDups.filter s.done).length = fs0.eraseDups.length ↔ ∀ f ∈ fs0, s.done f = true := by
    rw [List.length_filter_eq_length_iff]; exact ⟨fun h f hf => h f ((hmem f).2 hf), fun h f hf => h f ((hmem f).1 hf)⟩
  have hne : fs0.eraseDups.filter s.done ≠ [] ↔ ∃ f ∈ fs0, s.done f = true := by
    constructor
    · intro h; obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ h; exact ⟨f, (hD0 f).1 hf⟩
    · rintro ⟨f, h1, h2⟩ h; have := (hD0 f).2 ⟨h1, h2⟩; rw [h] at this; cases this
  have hany : (fs0.eraseDups.filter s.done).any s.failed = true ↔ ∃ f ∈ fs0, s.done f = true ∧ s.failed f = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨f, h1, h2⟩; exact ⟨f, ((hD0 f).1 h1).1, ((hD0 f).1 h1).2, h2⟩
    · rintro ⟨f, h1, h2, h3⟩; exact ⟨f, (hD0 f).2 ⟨h1, h2⟩, h3⟩
  -- a return before the waiter
  have early : (∀ f, Complete s ([] : List (Nat × Kind)) f ↔ s.done f = true) := fun f => by simp [Complete]
  have hE0 : Enough s fs0 mode [] ↔ (∀ f ∈ fs0, s.done f = true) ∨ (mode = .one ∧ ∃ f ∈ fs0, s.done f = true) ∨ (mode = .failure ∧ ∃ f ∈ fs0, s.done f = true ∧ s.failed f = true) := by
    unfold Enough; simp only [early, List.not_mem_nil, or_false, List.map_nil, and_false, exists_false]
  have now : Enough s fs0 mode [] → ∃ n D N, (Except.ok (fs0.eraseDups.filter s.done, fs0.eraseDups.filter fun f => !(fs0.eraseDups.filter s.done).contains f) : Except V (List Nat × List Nat)) = .ok (D, N) ∧ D.Nodup ∧ N.Nodup ∧
      (∀ f, f ∈ D ↔ f ∈ fs0 ∧ Complete s (later.take n) f) ∧ (∀ f, f ∈ N ↔ f ∈ fs0 ∧ ¬Complete s (later.take n) f) ∧
      (Enough s fs0 mode [] → n = 0) ∧
      (∀ m, 0 < m → m ≤ later.length → Enough s fs0 mode (later.take m) → (∀ k, k < m → ¬Enough s fs0 mode (later.take k)) → n = min (m + race) later.length) ∧
      ((∀ k, k ≤ later.length → ¬Enough s fs0 mode (later.take k)) → n = later.length) := by
    intro h
    refine ⟨0, _, _, rfl, (nodup_eraseDups _).filter _, (nodup_eraseDups _).filter _, fun f => by rw [hD0, List.take_zero, early], fun f => ?_, fun _ => rfl,
      fun m h1 _ _ h2 => absurd h (h2 0 h1), fun h1 => absurd h (h1 0 (by omega))⟩
    rw [List.mem_filter, hmem, List.take_zero, early]
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, hD0]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 ⟨h1, h3⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 h3.2⟩⟩
  unfold waitF
  dsimp only
  constructor
  · rintro ⟨f, h1, h2⟩
    have hn : ¬(fs0.eraseDups.filter s.done).length = fs0.eraseDups.length := by
      rw [hall]; intro h; rw [h f h1] at h2; cases h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro r (rfl | rfl) <;> rw [if_neg (by simp), if_neg (by simp), if_neg hn] <;> rfl
    · rintro c m (rfl | ⟨rs, rfl⟩) <;> rw [if_neg (by simp), if_neg (by simp), if_neg hn] <;> rfl
    · rintro rfl; rw [if_neg (by simp), if_neg (by simp), if_neg hn]; rfl
    · rintro r x rs rfl; rw [if_neg (by simp), if_neg (by simp), if_neg hn]; rfl
  · intro hm
    by_cases c1 : mode = .one ∧ fs0.eraseDups.filter s.done ≠ []
    · rw [if_pos c1]; exact now (hE0.2 (.inr (.inl ⟨c1.1, hne.1 c1.2⟩)))
    rw [if_neg c1]
    by_cases c2 : mode = .failure ∧ fs0.eraseDups.filter s.done ≠ [] ∧ (fs0.eraseDups.filter s.done).any s.failed = true
    · rw [if_pos c2]; exact now (hE0.2 (.inr (.inr ⟨c2.1, hany.1 c2.2.2⟩)))
    rw [if_neg c2]
    by_cases c3 : (fs0.eraseDups.filter s.done).length = fs0.eraseDups.length
    · rw [if_pos c3]; exact now (hE0.2 (.inl (hall.1 c3)))
    rw [if_neg c3]
    have nE : ¬Enough s fs0 mode [] := by
      rw [hE0]; rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact c3 (hall.2 h)
      · exact c1 ⟨h1, hne.2 h2⟩
      · exact c2 ⟨h1, hne.2 (by obtain ⟨f, a, b, _⟩ := h2; exact ⟨f, a, b⟩), hany.2 h2⟩
    have hm : mode.known = true := by
      rcases hm with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> rfl
      · exact absurd (hall.2 h) c3
    have hp : ((fs0.eraseDups.countP fun f => !s.done f : Nat) : Int) = (openF s fs0 (([] : List (Nat × Kind)).map Prod.fst)).length := by
      rw [List.countP_eq_length_filter]; unfold openF; simp
    have key := consume_spec s fs0 mode later [] _ hp (by simpa using hn) hl nE
    simp only [List.nil_append] at key
    -- the result, when the first `n` have completed
    have fin : ∀ n, let done := fs0.eraseDups.filter s.done ++ ((later.take n).map Prod.fst).filter fun f => !(fs0.eraseDups.filter s.done).contains f
        done.Nodup ∧ (fs0.eraseDups.filter fun f => !done.contains f).Nodup ∧ (∀ f, f ∈ done ↔ f ∈ fs0 ∧ Complete s (later.take n) f) ∧
        ∀ f, f ∈ (fs0.eraseDups.filter fun f => !done.contains f) ↔ f ∈ fs0 ∧ ¬Complete s (later.take n) f := by
      intro n
      dsimp only
      have hsub : ((later.take n).map Prod.fst).Sublist (later.map Prod.fst) := (List.take_sublist _ _).map _
      have hd : ∀ f, f ∈ fs0.eraseDups.filter s.done ++ ((later.take n).map Prod.fst).filter (fun f => !(fs0.eraseDups.filter s.done).contains f) ↔ f ∈ fs0 ∧ Complete s (later.take n) f := by
        intro f
        rw [List.mem_append, hD0, List.mem_filter]
        simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, hD0]
        unfold Complete
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
          · exact ⟨h1, .inl h2⟩
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hsub.subset h1); exact ⟨(hl p hp).1, .inr h1⟩
        · rintro ⟨h1, h2 | h2⟩
          · exact .inl ⟨h1, h2⟩
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hsub.subset h2)
            exact .inr ⟨h2, fun h3 => by rw [(hl p hp).2] at h3; cases h3.2⟩
      refine ⟨List.nodup_append.2 ⟨(nodup_eraseDups _).filter _, (hsub.nodup hn).filter _, ?_⟩, (nodup_eraseDups _).filter _, hd, fun f => ?_⟩
      · rintro a h1 b h2 rfl
        rw [List.mem_filter] at h2; simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h2; exact h2.2 h1
      · rw [List.mem_filter, hmem]; simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, hd]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 ⟨h1, h3⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 h3.2⟩⟩
    rw [if_neg (by rw [hm]; simp)]
    rcases key with ⟨m, h1, h2, h3, h4, h5⟩ | ⟨h4, h5⟩
    · have ht : later.take m ++ (later.drop m).take race = later.take (min (m + race) later.length) := by
        rw [← List.take_add]
        rcases Nat.le_total (m + race) later.length with h | h
        · rw [Nat.min_eq_left h]
        · rw [Nat.min_eq_right h, List.take_of_length_le h, List.take_length]
      rw [h5]; dsimp only; rw [ht]
      obtain ⟨f1, f2, f3, f4⟩ := fin (min (m + race) later.length)
      refine ⟨_, _, _, rfl, f1, f2, f3, f4, fun h => absurd h nE, fun m' h1' h2' h3' h4' => ?_, fun h => absurd h3 (h m h2)⟩
      have : m' = m := by
        rcases Nat.lt_trichotomy m' m with h | h | h
        · exact absurd h3' (h4 m' h)
        · exact h
        · exact absurd h3 (h4' m h)
      rw [this]
    · rw [h5]; dsimp only; rw [List.take_nil, List.append_nil]
      obtain ⟨f1, f2, f3, f4⟩ := fin later.length
      rw [List.take_length] at f1 f2 f3 f4
      exact ⟨later.length, _, _, rfl, f1, f2, by rw [List.take_length]; exact f3, by rw [List.take_length]; exact f4, fun h => absurd h nE, fun m _ h2 h3 _ => absurd h3 (h4 m h2), fun _ => rfl⟩

end PyLean.CoreLibs.ValMod.Pool
