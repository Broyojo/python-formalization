import PyLean.TextLibs.Lg.Obj

/-! The mirrored bodies of the manager and the loggers, run in the outside of Lg/Obj.lean, compute the functions of Lg/Tree.lean and Lg/CacheLaws.lean. -/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs bind_run pure_run raise_run)

theorem bOk {α β : Type} {m : LM α} {f : α → LM β} {s s' : C × Its} {a : α} (h : m s = (.ok a, s')) : (m >>= f) s = f a s' := by rw [bind_run, h]
/-- The next step is run. -/
macro "stp" : tactic => `(tactic| (refine Eq.trans (bOk rfl) ?_; try dsimp only))
macro "stp" "by" t:tacticSeq : tactic => `(tactic| (refine Eq.trans (bOk (by $t)) ?_; try dsimp only))
theorem over_run {β : Type} {W : World (C × Its) Ob} (hn : W.next = prim.next) {body : β → Ob → LM β} {f : β → Ob → C → β × C} (P : C → Prop) {it : Ob} {l : List Ob}
    (hb : ∀ x ∈ l, ∀ b c i, P c → body b x (c, i) = (.ok (f b x c).1, ((f b x c).2, i)) ∧ P (f b x c).2) {c : C} {i : Its} (hp : P c)
    (hit : W.call "iter(_)" [it] (c, i) = (.ok (.it i.2), (c, (upd i.1 i.2 l, i.2 + 1)))) {n : Nat} (hl : l.length < n) (b : β) :
    ∃ i', over W n it b body (c, i) = (.ok (l.foldl (fun p x => f p.1 x p.2) (b, c)).1, ((l.foldl (fun p x => f p.1 x p.2) (b, c)).2, i')) := by
  unfold over; rw [bOk hit]
  have : ∀ (l : List Ob) (n : Nat) (b : β) (c : C) (i : Its) (k : Nat), i.1 k = l → l.length < n → P c → (∀ x ∈ l, ∀ b c i, P c → body b x (c, i) = (.ok (f b x c).1, ((f b x c).2, i)) ∧ P (f b x c).2) →
      ∃ i', forX W body (.it k) n b (c, i) = (.ok (l.foldl (fun p x => f p.1 x p.2) (b, c)).1, ((l.foldl (fun p x => f p.1 x p.2) (b, c)).2, i')) := by
    intro l; induction l with
    | nil =>
      intro n b c i k hi hl _ _; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine ⟨i, ?_⟩; unfold forX whileX
      have e : W.next (.it k) (c, i) = (.ok none, (c, i)) := by rw [hn]; show (match i.1 k with | [] => _ | _ :: _ => _ : _ × _) = _; rw [hi]
      rw [bOk (a := .inr b) (s' := (c, i)) (by rw [bOk e]; rfl)]; rfl
    | cons x l ih =>
      intro n b c i k hi hl hp hb; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have e : W.next (.it k) (c, i) = (.ok (some x), (c, (upd i.1 k l, i.2))) := by rw [hn]; show (match i.1 k with | [] => _ | _ :: _ => _ : _ × _) = _; rw [hi]
      have hx := hb x List.mem_cons_self b c (upd i.1 k l, i.2) hp
      obtain ⟨i', h⟩ := ih n (f b x c).1 (f b x c).2 (upd i.1 k l, i.2) k upd_same (by simp at hl; omega) hx.2 fun y hy => hb y (List.mem_cons_of_mem _ hy)
      refine ⟨i', ?_⟩; unfold forX whileX
      rw [bOk (a := .inl (f b x c).1) (s' := ((f b x c).2, (upd i.1 k l, i.2))) (by rw [bOk e]; dsimp only; rw [bOk hx.1]; rfl)]
      exact h
  exact this l n b c _ i.2 upd_same hl hp hb

/-! ### getEffectiveLevel, isEnabledFor -/

theorem level_run {c : C} {i : Its} : ∀ (m : Nat) (p : Option Ref) (v : Int), effW c m p = some v → ∀ n, m ≤ n → effectiveLevel lev1 n (ofPar p) (c, i) = (.ok (.int v), (c, i)) := by
  intro m; induction m with
  | zero => intro p v h; cases h
  | succ m ih =>
    intro p v h n hn; obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    unfold effectiveLevel whileX
    cases p with
    | none => unfold effW at h; cases h; rfl
    | some r =>
      unfold effW at h
      by_cases e : c.lev r ≠ 0
      · rw [ite_eq_left e] at h; cases h
        refine (bOk (a := .inr (.int (c.lev r))) (s' := (c, i)) ?_).trans rfl
        stp; stp; stp
        rw [decide_eq_true e]; rfl
      · rw [ite_eq_right e] at h
        have q := ih _ v h n (by omega)
        refine (bOk (a := .inl (ofPar (upOf c r))) (s' := (c, i)) ?_).trans ?_
        · stp; stp; stp
          rw [decide_eq_false e]; rfl
        · exact q
/-- The body of `isEnabledFor` gives the answer of `asked` and leaves the cache that it leaves. -/
theorem enabled_run {c : C} {i : Its} {r : Ref} {l : Int} {b : Bool} (h : (asked c r l).1 = some b) {n : Nat} (hn : size r + 2 ≤ n) :
    isEnabledFor (lev2 n) (.log r, .int l) (c, i) = (.ok (.bool b), ((asked c r l).2, i)) := by
  unfold isEnabledFor asked at *; dsimp only
  stp; stp
  by_cases hd : c.dis r = true
  · rw [ite_eq_left hd] at h ⊢; cases h; rw [ite_eq_left hd]; rfl
  rw [ite_eq_right hd] at h ⊢; rw [ite_eq_right hd]
  cases hc : c.cache r l with
  | some b' =>
    rw [hc] at h; cases h
    have : (do (lev2 n).call "_[_]" [← (lev2 n).attr "_cache" (.log r), .int l] : LM Ob) (c, i) = (.ok (.bool b), (c, i)) := by
      stp; show (match c.cache r l with | some b => _ | none => _ : _ × _) = _; rw [hc]
    unfold tryX; rw [this]
  | none =>
    rw [hc] at h; dsimp only at h ⊢
    have : (do (lev2 n).call "_[_]" [← (lev2 n).attr "_cache" (.log r), .int l] : LM Ob) (c, i) = (.error (.exc "KeyError" [.int l]), (c, i)) := by
      stp; show (match c.cache r l with | some b => _ | none => _ : _ × _) = _; rw [hc]
    unfold tryX; rw [this]
    show locked (lev2 n) _ (c, i) = _
    unfold locked withX; stp
    unfold plainAns at h ⊢; rw [ite_eq_right hd] at h ⊢
    unfold finallyX
    by_cases ho : l ≤ c.off
    · rw [ite_eq_left ho] at h ⊢; cases h; dsimp only
      have : ∀ g : LM Ob, (do
          if (← asks (lev2 n) "_ >= _" [← (lev2 n).attr "disable" (← (lev2 n).attr "manager" (.log r)), .int l]) = true then
            do_ (lev2 n) "_[_] = _" [← (lev2 n).attr "_cache" (.log r), .int l, (lev2 n).bool false]
            return (lev2 n).bool false
          else g : LM Ob) (c, i) = (.ok (.bool false), ({ c with cache := upd c.cache r (upd (c.cache r) l (some false)) }, i)) := fun g => by
        stp; stp; stp by
          unfold asks; stp; rfl
        rw [ite_eq_left (decide_eq_true ho)]; rfl
      rw [this]; rfl
    · rw [ite_eq_right ho] at h ⊢
      cases he : effW c (size r + 2) (some r) with
      | none => rw [he] at h; cases h
      | some e =>
      rw [he] at h; cases h; dsimp only [Option.map]
      have lr := level_run (c := c) (i := i) _ (some r) e he n hn
      have : ∀ g : LM Ob, (do
          if (← asks (lev2 n) "_ >= _" [← (lev2 n).attr "disable" (← (lev2 n).attr "manager" (.log r)), .int l]) = true then g
          else
            let b ← (lev2 n).call "_ >= _" [.int l, ← (lev2 n).call "_.getEffectiveLevel()" [.log r]]
            do_ (lev2 n) "_[_] = _" [← (lev2 n).attr "_cache" (.log r), .int l, b]
            return b : LM Ob) (c, i) = (.ok (.bool (decide (e ≤ l))), ({ c with cache := upd c.cache r (upd (c.cache r) l (some (decide (e ≤ l)))) }, i)) := fun g => by
        stp; stp; stp by
          unfold asks; stp; rfl
        rw [ite_eq_right (by rw [decide_eq_false ho]; intro h; cases h)]
        refine (bOk (show (lev2 n).call "_.getEffectiveLevel()" [.log r] (c, i) = _ from lr)).trans ?_
        rfl
      rw [this]; rfl

/-! ### setLevel, disable and the caches -/

theorem clear_run (c : C) (i : Its) {n : Nat} (hn : c.keys.length < n) : ∃ i', clearCache lev1 n .mgr (c, i) = (.ok (), (clr c, i')) := by
  let f : Unit → Ob → C → Unit × C := fun _ x c => ((), match x with | .log r => { c with cache := upd c.cache r fun _ => none } | _ => c)
  obtain ⟨i', h⟩ := over_run (W := lev1) rfl (f := f) (fun _ => True) (it := .lst (c.keys.map fun t => entOb t (c.D t))) (l := c.keys.map fun t => entOb t (c.D t))
    (body := fun _ l => do if (← lev1.test "isinstance(_, Logger)" [l]) = true then do_ lev1 "_.clear()" [← lev1.attr "_cache" l]) (fun x hx _ c' i _ => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
      refine ⟨?_, trivial⟩; cases c.D t <;> rfl) trivial rfl (n := n) (by simpa using hn) () (c := c) (i := i)
  refine ⟨i', ?_⟩
  unfold clearCache locked withX; stp; unfold finallyX
  have body : (do
      over lev1 n (← lev1.call "_.values()" [← lev1.attr "loggerDict" .mgr]) () fun _ l => do if (← lev1.test "isinstance(_, Logger)" [l]) = true then do_ lev1 "_.clear()" [← lev1.attr "_cache" l]
      do_ lev1 "_.clear()" [← lev1.attr "_cache" (← lev1.attr "root" .mgr)] : LM Unit) (c, i) = (.ok (), (clr c, i')) := by
    stp; stp
    refine (bOk h).trans ?_
    stp; stp
    have fold : ∀ (l : List T) (c' : C), (l.map fun t => entOb t (c.D t)).foldl (fun p x => f p.1 x p.2) ((), c') = ((), { c' with cache := fun r => if ∃ t, r = some t ∧ t ∈ l ∧ c.D t = .log then fun _ => none else c'.cache r }) := by
      intro l; induction l with
      | nil => intro c'; simp
      | cons t l ih =>
        intro c'; rw [List.map_cons, List.foldl_cons]
        have hf : f () (entOb t (c.D t)) c' = ((), if c.D t = .log then { c' with cache := upd c'.cache (some t) fun _ => none } else c') := by unfold entOb; cases c.D t <;> rfl
        dsimp only; rw [hf, ih]; congr 1
        by_cases e : c.D t = .log
        · rw [ite_eq_left e]; dsimp only; congr 1; funext r
          by_cases a : r = some t
          · subst a; rw [upd_same, ite_eq_left (⟨t, rfl, List.mem_cons_self, e⟩ : ∃ u, some t = some u ∧ u ∈ t :: l ∧ c.D u = .log)]; split <;> rfl
          · rw [upd_ne a]; have : (∃ u, r = some u ∧ u ∈ t :: l ∧ c.D u = .log) ↔ ∃ u, r = some u ∧ u ∈ l ∧ c.D u = .log :=
              ⟨fun ⟨u, x, y, z⟩ => ⟨u, x, (List.mem_cons.1 y).resolve_left fun h => a (h ▸ x), z⟩, fun ⟨u, x, y, z⟩ => ⟨u, x, List.mem_cons_of_mem _ y, z⟩⟩
            simp only [this]
        · rw [ite_eq_right e]; congr 1; funext r
          have : (∃ u, r = some u ∧ u ∈ t :: l ∧ c.D u = .log) ↔ ∃ u, r = some u ∧ u ∈ l ∧ c.D u = .log :=
            ⟨fun ⟨u, x, y, z⟩ => ⟨u, x, (List.mem_cons.1 y).resolve_left fun h => e (h ▸ z), z⟩, fun ⟨u, x, y, z⟩ => ⟨u, x, List.mem_cons_of_mem _ y, z⟩⟩
          simp only [this]
    show ((.ok (), (({ ((c.keys.map fun t => entOb t (c.D t)).foldl (fun p x => f p.1 x p.2) ((), c)).2 with cache := upd ((c.keys.map fun t => entOb t (c.D t)).foldl (fun p x => f p.1 x p.2) ((), c)).2.cache none fun _ => none } : C), i')) : Except Ob Unit × (C × Its)) = _
    rw [fold]; refine congrArg (fun x => (Except.ok (), (x, i'))) ?_
    unfold clr; dsimp only; congr 1; funext r
    cases r with
    | none => rw [upd_same]; rfl
    | some t => rw [upd_ne (by intro h; cases h)]; unfold found; simp
  rw [body]; rfl
theorem check_run (l : Int) (s : C × Its) : lev1.call "_checkLevel(_)" [.int l] s = (.ok (.int l), s) := rfl
/-- The body of `Logger.setLevel` -/
theorem setLevel_run (c : C) (i : Its) (r : Ref) (l : Int) {n : Nat} (hn : c.keys.length < n) : ∃ i', loggerSetLevel (lev2 n) (.log r, .int l) (c, i) = (.ok (), (clr { c with lev := upd c.lev r l }, i')) := by
  obtain ⟨i', h⟩ := clear_run { c with lev := upd c.lev r l } i hn
  refine ⟨i', ?_⟩; unfold loggerSetLevel; dsimp only
  refine (bOk (s' := ({ c with lev := upd c.lev r l }, i)) (a := ()) (by unfold putLevel; stp; cases r <;> rfl)).trans ?_
  stp
  show (do let _ ← (do clearCache lev1 n .mgr; return .none : LM Ob) : LM Unit) _ = _
  refine (bOk (a := .none) (s' := (clr { c with lev := upd c.lev r l }, i')) ?_).trans rfl
  exact (bOk h).trans rfl
/-- The body of `logging.disable`, with the setter of `Manager.disable` -/
theorem disable_run (c : C) (i : Its) (l : Int) {n : Nat} (hn : c.keys.length < n) : ∃ i', disable (lev2 n) (some (.int l)) (c, i) = (.ok (), (clr { c with off := l }, i')) := by
  obtain ⟨i', h⟩ := clear_run { c with off := l } i hn
  refine ⟨i', ?_⟩; unfold disable; stp
  refine (bOk (m := (lev2 n).setattr "disable" .mgr (.int l)) (s' := ({ c with off := l }, i)) (a := ()) rfl).trans ?_
  stp
  show (do let _ ← (do clearCache lev1 n .mgr; return .none : LM Ob) : LM Unit) _ = _
  refine (bOk (a := .none) (s' := (clr { c with off := l }, i')) ?_).trans rfl
  exact (bOk h).trans rfl
end PyLean.TextLibs.Lg
