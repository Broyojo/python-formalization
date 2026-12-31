import PyLean.CoreLibs.Unr.Proofs

/-! What the laws of Unr mean for a program: no exception is left behind, and without sys.stderr nothing is written. -/

namespace PyLean.CoreLibs.Unr

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Osv (u8)

section
variable {O S : Type}
/-- The function comes back with no exception set, or the process has ended. -/
def Quiet (y : R O S Unit) : Prop := (∃ s', y = (.ok (), s') ∧ s'.cur = none) ∨ ∃ m s', y = (.error m, s')
end
structure Deep (F : Fns) : Prop where
  /-- Whatever the hook, sys.stderr and the exception do, no exception is set afterwards. -/
  quiet : ∀ {O S : Type} [DecidableEq O] (W : World O S) d f obj s y, Gives (F.unraisable W d f obj) s y → Quiet y
  /-- sys.stderr that is None or missing: the default hook writes nothing and asks no object for its text. -/
  silent : ∀ {O S : Type} [DecidableEq O] (W : World O S) a s s' f, W.isArgs a s = true → W.stderr s = (.ok f, s') → f = none ∨ f = some W.none → Gives (F.default W a) s (.ok (some W.none), s')

section
variable {O S α : Type} [DecidableEq O] {W : World O S} {s : St O S} {y : R O S Unit}
omit [DecidableEq O] in
theorem beh_quiet {A : R O S α → Prop} {K : α → St O S → Prop} (h : Behind A y K) (g : ∀ a s, K a s → Quiet y) : Quiet y := by
  obtain ⟨⟨r, s⟩, a, b⟩ := h
  cases r with
  | ok a => exact g _ _ b
  | error e => exact .inr ⟨e, s, b⟩
omit [DecidableEq O] in
theorem obj_or {x : Option O} {N G : Prop} {K : O → Prop} (h : Obj W x N K) (h1 : N → G) (h2 : ∀ v, K v → G) : G := by
  cases x with
  | none => exact h1 (h.1 (.inl rfl))
  | some v => exact (Classical.em (v = W.none)).elim (fun e => h1 (h.1 (.inr (by rw [e])))) fun e => h2 v (h.2 v rfl e)
omit [DecidableEq O] in
theorem fetch_quiet {K : Option O → Option O → Option O → St O S → Prop} (h : FetchAt W.toWorld s K) (g : ∀ t v b s, K t v b s → Quiet y) : Quiet y := by
  unfold FetchAt at h
  cases e : s.cur with
  | none => exact g _ _ _ _ (h.1 e)
  | some x => exact g _ _ _ _ (h.2 x e)
theorem last_quiet {t v b msg obj : Option O} (h : LastAt W y t v b msg obj s) : Quiet y := beh_quiet h fun _ _ g => .inl ⟨_, g, rfl⟩
theorem error_quiet {m : String} {obj : Option O} (h : ErrorAt W y m obj s) : Quiet y := by
  unfold ErrorAt at h
  exact call_fx h (fun _ _ _ g => fetch_quiet g fun _ _ _ _ => last_quiet) fun _ _ g => fetch_quiet g fun _ _ _ _ => last_quiet
theorem hook_quiet {t v b msg obj : Option O} (h : HookAt W y t v b msg obj s) : Quiet y := by
  refine call_fx (h _ _ _ _ _ or_self or_self or_self or_self or_self) (fun _ _ _ => error_quiet) fun a s g => ?_
  refine (Classical.em (s.cur = none)).elim (fun e => ?_) fun e => error_quiet (g.1 e)
  refine call_fx (g.2 e) (fun _ _ _ => error_quiet) fun h s g => ?_
  cases h with
  | none => exact last_quiet (g.1 rfl)
  | some h => exact call_fx (g.2 h rfl) (fun _ _ _ => error_quiet) fun _ s g => (Classical.em (h = W.none)).elim (fun e => last_quiet (g.1 e)) fun e => (call_fx (g.2 e) (fun _ _ _ => error_quiet) fun _ s g => .inl ⟨_, g, rfl⟩)
theorem msg_quiet {f : Option (List (Pc O))} {t v b obj : Option O} (h : MsgAt W y f t v b obj s) : Quiet y := by
  cases f with
  | none => exact hook_quiet (h.1 rfl)
  | some f => exact call_fx (h.2 f rfl) (fun _ _ _ => hook_quiet) fun _ _ => hook_quiet
theorem unr_quiet {d : Nat} {f : Option (List (Pc O))} {obj : Option O} (h : UnrAt W y d f obj s) : Quiet y := by
  refine fetch_quiet h fun t v b s g => (Classical.em (t = none)).elim (fun e => last_quiet (g.1 e)) fun e => ?_
  have go {b : Option O} {s : St O S} (h : Behind (NormAll W.toWorld d t v b s) y fun r s => Obj W r.2.2 (MsgAt W y f r.1 r.2.1 r.2.2 obj s) fun b =>
      (W.isTb b s = false → MsgAt W y f r.1 r.2.1 (some b) obj s) ∧
      (W.isTb b s = true → Opt r.2.1 (Crash y s) fun v => Call (W.setTb v b s) (fun s => MsgAt W y f r.1 (some v) (some b) obj (s.set none)) fun _ s => MsgAt W y f r.1 (some v) (some b) obj s)) : Quiet y := by
    refine beh_quiet h fun r s h => obj_or h msg_quiet fun b g => ?_
    cases i : W.isTb b s with
    | false => exact msg_quiet (g.1 i)
    | true => cases j : r.2.1 with
      | none => exact .inr ⟨_, _, (g.2 i).1 j⟩
      | some v => exact call_fx ((g.2 i).2 v j) (fun _ _ _ => msg_quiet) fun _ _ => msg_quiet
  have g := g.2 e
  cases b with
  | some b => exact go (g.2 b rfl)
  | none =>
    have g := g.1 rfl
    cases i : W.frameTb s with
    | none => exact go (g.1 i)
    | some k => exact call_fx (g.2 k i) (fun _ _ _ h => go h) fun _ _ h => go h
theorem deep : Deep fns where
  quiet _ _ _ _ _ _ h := unr_quiet (unr_iff.2 h)
  silent W a s s' f h1 h2 h3 := by
    refine (law.default W a s _).1 ⟨fun h => absurd (h1.symm.trans h) nofun, fun _ t v b msg obj _ => ⟨(.ok true, s'), ?_, fun _ => rfl, nofun⟩⟩
    show Call (W.stderr s) _ _
    rw [h2]
    exact ⟨fun _ => rfl, fun v a b => by rcases h3 with h | h; cases h.symm.trans a; exact absurd (Option.some.inj (a.symm.trans h)) b⟩
end
end PyLean.CoreLibs.Unr
