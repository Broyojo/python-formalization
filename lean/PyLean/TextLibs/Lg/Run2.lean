import PyLean.TextLibs.Lg.Run

/-! `Manager.getLogger` and `Logger.callHandlers`, run in the outside of Lg/Obj.lean -/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs bind_run pure_run raise_run)

theorem upd_self {A B : Type} [DecidableEq A] {f : A → B} {a : A} : upd f a (f a) = f := funext fun x => by unfold upd; split; subst_vars; rfl; rfl
def refOb : Option T → Ob | none => .none | some u => .log (some u)
def withD (c : C) (d : (T → Ent) × List T) : C := { c with D := d.1, keys := d.2 }
/-- The placeholder or logger for one name above -/
theorem step_run (c : C) (i : Its) (t u : T) : parentStep lev1 .mgr (.log (some t)) .none (.str u) (c, i) =
    (.ok (match c.D u with | .log => .log (some u) | _ => .none),
      (match c.D u with | .no => { c with D := upd c.D u (.ph [t]), keys := c.keys ++ [u] } | .ph l => { c with D := upd c.D u (.ph (if t ∈ l then l else l ++ [t])) } | .log => c, i)) := by
  unfold parentStep; stp
  refine Eq.trans (bOk (a := !(c.D u == .no)) (s' := (c, i)) rfl) ?_
  cases h : c.D u with
  | no => rfl
  | log =>
    have : (!(Ent.log == Ent.no)) = true := by decide
    rw [this]; dsimp only
    refine Eq.trans (ite_apply_run (by decide)) ?_
    stp
    refine Eq.trans (bOk (a := entOb u (c.D u)) (s' := (c, i)) rfl) ?_
    rw [h]; rfl
  | ph l =>
    have : (!(Ent.ph l == Ent.no)) = true := by simp
    rw [this]
    refine Eq.trans (ite_apply_run (by decide)) ?_
    stp
    refine Eq.trans (bOk (a := entOb u (c.D u)) (s' := (c, i)) rfl) ?_
    rw [h]
    refine Eq.trans (bOk (a := false) (s' := (c, i)) rfl) ?_
    refine Eq.trans (bOk (a := true) (s' := (c, i)) rfl) ?_
    show (do do_ lev1 "_.append(_)" [.ph u, .log (some t)]; return .none : LM Ob) (c, i) = _
    have : placeAppend prim (.ph u, .log (some t)) (c, i) = (.ok (), ({ c with D := upd c.D u (.ph (if t ∈ l then l else l ++ [t])) }, i)) := by
      unfold placeAppend; stp
      have hm : mem t (c.D u) = decide (t ∈ l) := by rw [h]; rfl
      refine Eq.trans (bOk (a := decide (t ∈ l)) (s' := (c, i)) (by rw [← hm]; rfl)) ?_
      by_cases e : t ∈ l
      · rw [decide_eq_true e, ite_eq_left e, ← h, upd_self]; rfl
      · rw [decide_eq_false e, ite_eq_right e]
        show (_, (({ c with D := upd c.D u (match c.D u with | .ph l => .ph (l ++ [t]) | e => e) } : C), i)) = _
        rw [h]
    refine Eq.trans (bOk (a := ()) (s' := _) ?_) rfl
    show (do let _ ← (do placeAppend prim (.ph u, .log (some t)); return .none : LM Ob) : LM Unit) (c, i) = _
    exact Eq.trans (bOk (a := .none) (s' := _) (Eq.trans (bOk this) rfl)) rfl
where
  ite_apply_run {α : Type} {b : Bool} {x y : LM α} {s : C × Its} (h : b = true) : (if b = false then x else y) s = y s := by rw [h]; rfl
theorem loop_run (t : T) : ∀ (m n : Nat) (j : Int) (c : C) (i : Its), j < m → m < n →
    parentLoop lev1 n .mgr (.log (some t)) (.str t) j (c, i) = (.ok (refOb (walk t m j (c.D, c.keys)).2), (withD c (walk t m j (c.D, c.keys)).1, i)) := by
  have stop : ∀ (n : Nat) (j : Int) (c : C) (i : Its) (o : Ob), 0 < n → (j ≤ 0 ∨ ∃ r, o = .log r) → whileX lev1 (fun (x : Int × Ob) => do
      if (← andM (return decide (0 < x.1)) (do return !(← lev1.truth x.2))) = true then
        let rv ← parentStep lev1 .mgr (.log (some t)) x.2 (← lev1.call "_[:_]" [Ob.str t, lev1.int x.1])
        return .inl (← lev1.num "_.rfind(_, _, _)" [Ob.str t, lev1.s ".", lev1.int 0, lev1.int (x.1 - 1)], rv)
      else return .inr x.2) n (j, o) (c, i) = (.ok o, (c, i)) := by
    intro n j c i o hn h; obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    unfold whileX
    refine (bOk (a := .inr o) (s' := (c, i)) ?_).trans rfl
    have : andM (return decide (0 < j)) (do return !(← lev1.truth o) : LM Bool) (c, i) = (.ok false, (c, i)) := by
      unfold andM; refine Eq.trans (bOk (a := decide (0 < j)) (s' := (c, i)) rfl) ?_
      rcases h with h | ⟨r, rfl⟩
      · rw [decide_eq_false (by omega)]; rfl
      · cases decide (0 < j) <;> rfl
    exact (bOk this).trans rfl
  intro m; induction m with
  | zero =>
    intro n j c i hj hn; unfold parentLoop walk
    exact stop n j c i .none (by omega) (.inl (by omega))
  | succ m ih =>
    intro n j c i hj hn
    by_cases h : 0 < j
    · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hr : rf t (j - 1).toNat < m := by
        rcases rf_spec t (j - 1).toNat with ⟨e, _⟩ | ⟨x, e, hx, _⟩ <;> rw [e] <;> omega
      unfold parentLoop walk whileX; rw [ite_eq_left h]
      have pass : ∀ o c', parentStep lev1 .mgr (.log (some t)) .none (.str (t.take j.toNat)) (c, i) = (.ok o, (c', i)) →
          (do
            if (← andM (return decide (0 < j)) (do return !(← lev1.truth .none))) = true then
              let rv ← parentStep lev1 .mgr (.log (some t)) .none (← lev1.call "_[:_]" [Ob.str t, lev1.int j])
              return .inl (← lev1.num "_.rfind(_, _, _)" [Ob.str t, lev1.s ".", lev1.int 0, lev1.int (j - 1)], rv)
            else return .inr .none : LM ((Int × Ob) ⊕ Ob)) (c, i) = (.ok (.inl (rf t (j - 1).toNat, o)), (c', i)) := fun o c' e => by
        have : andM (return decide (0 < j)) (do return !(← lev1.truth .none) : LM Bool) (c, i) = (.ok true, (c, i)) := by
          unfold andM; refine Eq.trans (bOk (a := decide (0 < j)) (s' := (c, i)) rfl) ?_
          rw [decide_eq_true h]; rfl
        refine Eq.trans (bOk this) ?_
        refine Eq.trans (b := (do
              let rv ← parentStep lev1 .mgr (.log (some t)) .none (← lev1.call "_[:_]" [Ob.str t, lev1.int j])
              return .inl (← lev1.num "_.rfind(_, _, _)" [Ob.str t, lev1.s ".", lev1.int 0, lev1.int (j - 1)], rv) : LM ((Int × Ob) ⊕ Ob)) (c, i)) rfl ?_
        refine Eq.trans (bOk (a := .str (t.take j.toNat)) (s' := (c, i)) rfl) ?_
        exact (bOk e).trans rfl
      have e := step_run c i t (t.take j.toNat)
      dsimp only
      cases hd : c.D (t.take j.toNat) with
      | log =>
        rw [hd] at e; dsimp only at e ⊢
        exact (bOk (pass _ _ e)).trans (stop n _ c i _ (by omega) (.inr ⟨_, rfl⟩))
      | no =>
        rw [hd] at e; dsimp only at e ⊢
        exact (bOk (pass _ _ e)).trans (ih n _ _ i hr (by omega))
      | ph l =>
        rw [hd] at e; dsimp only at e ⊢
        exact (bOk (pass _ _ e)).trans (ih n _ _ i hr (by omega))
    · unfold parentLoop walk; rw [ite_eq_right h]
      exact stop n j c i .none (by omega) (.inl (by omega))
/-- The body of `_fixupParents` -/
theorem parents_run (c : C) (i : Its) (t : T) {n : Nat} (hn : t.length + 1 < n) : fixupParents lev1 n (.mgr, .log (some t)) (c, i) = (.ok (), (parents c t, i)) := by
  unfold fixupParents parents; stp
  refine Eq.trans (bOk (a := rf t t.length) (s' := (c, i)) rfl) ?_
  have hr : rf t t.length < ((t.length + 1 : Nat) : Int) := by rcases rf_spec t t.length with ⟨e, _⟩ | ⟨x, e, hx, _⟩ <;> rw [e] <;> omega
  refine Eq.trans (bOk (loop_run t (t.length + 1) n _ c i hr hn)) ?_
  cases (walk t (t.length + 1) (rf t t.length) (c.D, c.keys)).2 <;> rfl
/-- The body of `_fixupChildren` -/
theorem children_run (c : C) (i : Its) (t u : T) (l : List T) (hD : held c u = l) (hp : ∀ k ∈ l, c.par k ≠ none) {n : Nat} (hn : l.length < n) :
    ∃ i', fixupChildren lev1 n (.mgr, .ph u, .log (some t)) (c, i) = (.ok (), ({ c with par := l.foldl (kid t) c.par }, i')) := by
  let f : Unit → Ob → C → Unit × C := fun _ x c => ((), match x with | .log (some k) => { c with par := kid t c.par k } | _ => c)
  have keep : ∀ (g : T → Option Ref) (k x : T), g x ≠ none → kid t g k x ≠ none := fun g k x h => by
    unfold kid; cases e : g k with
    | none => exact h
    | some p => dsimp only; split; exact h; unfold upd; repeat (first | split | (intro h'; cases h') | exact h)
  obtain ⟨i', h⟩ := over_run (W := lev1) rfl (f := f) (fun c' => ∀ k ∈ l, c'.par k ≠ none) (it := .lst (l.map fun k => .log (some k))) (l := l.map fun k => .log (some k)) (n := n)
    (body := fun _ c => do
      if (← lev1.test "_ != _" [← lev1.call "_[:_]" [← lev1.attr "name" (← lev1.attr "parent" c), lev1.int ((t.length : Nat) : Int)], .str t]) = true then
        lev1.setattr "parent" (.log (some t)) (← lev1.attr "parent" c)
        lev1.setattr "parent" c (.log (some t))) (fun x hx _ c' i hc => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      refine ⟨?_, fun x hx => keep _ _ _ (hc x hx)⟩
      cases e : c'.par k with
      | none => exact absurd e (hc k hk)
      | some p =>
        have a : ∀ {α : Type} (g : Ob → LM α), (lev1.attr "parent" (.log (some k)) >>= g) (c', i) = g (.log p) (c', i) := fun g => by
          refine Eq.trans (bOk (a := ofPar (c'.par k)) (s' := (c', i)) rfl) ?_; rw [e]; rfl
        rw [a]; stp; stp
        refine Eq.trans (bOk (a := decide ((nameOf p).take t.length ≠ t)) (s' := (c', i)) rfl) ?_
        show _ = ((.ok (), (({ c' with par := kid t c'.par k } : C), i)) : Except Ob Unit × (C × Its))
        unfold kid; rw [e]; dsimp only
        by_cases d : (nameOf p).take t.length = t
        · rw [decide_eq_false (not_not_intro d), ite_eq_left d]; rfl
        · rw [decide_eq_true d, ite_eq_right d]
          show (lev1.attr "parent" (.log (some k)) >>= _) (c', i) = _
          rw [a]; rfl) hp rfl (by simpa using hn) () (c := c) (i := i)
  refine ⟨i', ?_⟩; unfold fixupChildren; stp
  refine Eq.trans (bOk (a := ((t.length : Nat) : Int)) (s' := (c, i)) rfl) ?_
  stp
  refine Eq.trans (bOk (a := .lst (l.map fun k => .log (some k))) (s' := (c, i)) ?_) ?_
  · show ((.ok (.lst ((held c u).map fun t => .log (some t))), (c, i)) : Except Ob Ob × (C × Its)) = _; rw [hD]
  refine h.trans ?_
  have fold : ∀ (l : List T) (c' : C), (l.map fun k => Ob.log (some k)).foldl (fun p x => f p.1 x p.2) ((), c') = ((), { c' with par := l.foldl (kid t) c'.par }) := by
    intro l; induction l with
    | nil => intro; rfl
    | cons k l ih => intro c'; rw [List.map_cons, List.foldl_cons]; exact ih _
  rw [fold]
/-- The body of `Manager.getLogger` gives the logger of the name, and leaves what `getP` says. -/
theorem getLogger_run {c : C} (hi : Inv c) (i : Its) (t : T) {n : Nat} (hn : t.length + 1 < n) (hl : (oldKids c t).length < n) :
    ∃ i', getLogger_ (lev2 n) (.mgr, .str t) (c, i) = (.ok (.log (some t)), (getP c t, i')) := by
  have new : ∀ i, newLogger (lev2 n) .mgr (.str t) (c, i) = (.ok (.log (some t)), (fresh c t, i)) := fun i => by
    unfold newLogger orV now; rfl
  have par : ∀ (c' : C) i, (do do_ (lev2 n) "_._fixupParents(_)" [.mgr, .log (some t)]; return .log (some t) : LM Ob) (c', i) = (.ok (.log (some t)), (parents c' t, i)) := fun c' i => by
    refine (bOk (a := ()) (s' := (parents c' t, i)) ?_).trans rfl
    show (do let _ ← (do fixupParents lev1 n (.mgr, .log (some t)); return .none : LM Ob) : LM Unit) _ = _
    refine (bOk (a := .none) (s' := (parents c' t, i)) ?_).trans rfl
    exact (bOk (parents_run c' i t hn)).trans rfl
  suffices h : ∃ i', (do
      if (← (lev2 n).test "_ in _" [Ob.str t, ← (lev2 n).attr "loggerDict" .mgr]) = true then
        let r ← (lev2 n).call "_[_]" [← (lev2 n).attr "loggerDict" .mgr, .str t]
        if (← (lev2 n).test "isinstance(_, PlaceHolder)" [r]) = true then
          let l ← newLogger (lev2 n) .mgr (.str t)
          do_ (lev2 n) "_._fixupChildren(_, _)" [.mgr, r, l]
          do_ (lev2 n) "_._fixupParents(_)" [.mgr, l]
          return l
        else return r
      else
        let l ← newLogger (lev2 n) .mgr (.str t)
        do_ (lev2 n) "_._fixupParents(_)" [.mgr, l]
        return l : LM Ob) (c, i) = (.ok (.log (some t)), (getP c t, i')) by
    obtain ⟨i', h⟩ := h; refine ⟨i', ?_⟩
    unfold getLogger_ locked withX; stp
    show (do let f ← (lev2 n).call "_.__enter__()" [_]; finallyX _ _ : LM Ob) (c, i) = _
    stp; unfold finallyX; rw [h]; rfl
  cases hd : c.D t with
  | log =>
    refine ⟨i, ?_⟩; rw [getP_log hd]; stp
    refine Eq.trans (bOk (a := !(c.D t == .no)) (s' := (c, i)) rfl) ?_
    rw [hd, show (!(Ent.log == Ent.no)) = true by first | decide | simp, ite_eq_left rfl]; stp
    refine Eq.trans (bOk (a := entOb t (c.D t)) (s' := (c, i)) rfl) ?_
    rw [hd]; rfl
  | no =>
    refine ⟨i, ?_⟩
    have : getP c t = parents (fresh c t) t := by unfold getP; rw [hd]
    rw [this]; stp
    refine Eq.trans (bOk (a := !(c.D t == .no)) (s' := (c, i)) rfl) ?_
    rw [hd]
    exact (bOk (new i)).trans (par _ _)
  | ph l =>
    have ho : oldKids c t = l := by unfold oldKids; rw [hd]
    rw [ho] at hl
    have hk : ∀ k ∈ l, (fresh c t).par k ≠ none := fun k h => by
      have := hi.kids t l hd k h
      show upd c.par t none k ≠ none
      rw [upd_ne (fun e => by rw [e, hd] at this; cases this.1), (hi.par k this.1).2]; intro h; cases h
    -- the placeholder is not in the dict any more, but the loop has it
    have hh : held (fresh c t) t = l := by unfold held fresh; dsimp only; rw [upd_same]; dsimp only; rw [hd]; exact upd_same
    obtain ⟨i', h⟩ := children_run (fresh c t) i t t l hh hk hl
    refine ⟨i', ?_⟩
    have : getP c t = parents { fresh c t with par := l.foldl (kid t) (fresh c t).par } t := by unfold getP; rw [hd]
    rw [this]; stp
    refine Eq.trans (bOk (a := !(c.D t == .no)) (s' := (c, i)) rfl) ?_
    rw [hd, show (!(Ent.ph l == Ent.no)) = true by first | decide | simp, ite_eq_left rfl]; stp
    refine Eq.trans (bOk (a := entOb t (c.D t)) (s' := (c, i)) rfl) ?_
    rw [hd]
    refine Eq.trans (bOk (a := true) (s' := (c, i)) rfl) ?_
    refine Eq.trans (bOk (new i)) ?_
    refine Eq.trans (bOk (a := ()) (s' := ({ fresh c t with par := l.foldl (kid t) (fresh c t).par }, i')) ?_) (par _ _)
    show (do let _ ← (do fixupChildren lev1 n (.mgr, .ph t, .log (some t)); return .none : LM Ob) : LM Unit) _ = _
    refine Eq.trans (bOk (a := .none) (s' := ({ fresh c t with par := l.foldl (kid t) (fresh c t).par }, i')) ?_) rfl
    exact Eq.trans (bOk h) rfl

/-! ### callHandlers -/

theorem own_run {n : Nat} (hs : List Nat) (c : C) (i : Its) (r : Ref) (hr : c.hs r = hs) (hn : hs.length < n) (k : Int) :
    ∃ i', ownHandlers (lev2 n) n .rcd (.log r) k (c, i) = (.ok (k + hs.length), ({ c with got := c.got ++ hs.filter fun x => decide (c.hlev x ≤ c.rlev) }, i')) := by
  let f : Int → Ob → C → Int × C := fun k x c => (k + 1, match x with | .h x => if c.hlev x ≤ c.rlev then { c with got := c.got ++ [x] } else c | _ => c)
  obtain ⟨i', h⟩ := over_run (W := lev2 n) rfl (f := f) (fun _ => True) (it := .hs r) (l := hs.map .h) (n := n) (body := fun found x => do
      let l ← (lev2 n).attr "levelno" .rcd
      if (← (lev2 n).test "_ >= _" [l, ← (lev2 n).attr "level" x]) = true then do_ (lev2 n) "_.handle(_)" [x, .rcd]
      return found + 1) (fun x hx b c' i _ => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hx
    refine ⟨?_, trivial⟩; stp; stp
    refine Eq.trans (bOk (a := decide (c'.hlev x ≤ c'.rlev)) (s' := (c', i)) rfl) ?_
    show _ = ((.ok (b + 1), ((if c'.hlev x ≤ c'.rlev then { c' with got := c'.got ++ [x] } else c'), i)) : Except Ob Int × (C × Its))
    by_cases e : c'.hlev x ≤ c'.rlev
    · rw [decide_eq_true e, ite_eq_left e]; rfl
    · rw [decide_eq_false e, ite_eq_right e]; rfl) trivial (c := c) (i := i) (by subst hr; rfl) (by simpa using hn) k
  refine ⟨i', ?_⟩; unfold ownHandlers; stp; refine h.trans ?_
  have fold : ∀ (l : List Nat) (k : Int) (c' : C), (l.map Ob.h).foldl (fun p x => f p.1 x p.2) (k, c') = (k + l.length, { c' with got := c'.got ++ l.filter fun x => decide (c'.hlev x ≤ c'.rlev) }) := by
    intro l; induction l with
    | nil => intro k c'; simp
    | cons x l ih =>
      intro k c'; rw [List.map_cons, List.foldl_cons]; dsimp only [f]; rw [ih]
      by_cases e : c'.hlev x ≤ c'.rlev
      · rw [ite_eq_left e]; dsimp only; rw [List.filter_cons, ite_eq_left (decide_eq_true e), List.append_assoc]; refine Prod.ext ?_ rfl; simp; omega
      · rw [ite_eq_right e, List.filter_cons, ite_eq_right (by simpa using e)]; refine Prod.ext ?_ rfl; simp; omega
  rw [fold]
theorem up_run {c : C} : ∀ (m : Nat) (p : Option Ref) (l : List Nat), callW c m p = some l → ∀ n n', m ≤ n → (∀ r, (c.hs r).length < n') → ∀ (g : List Nat) (i : Its) (k : Int),
    ∃ i', whileX (lev2 n') (fun (x : Ob × Int) => do
      if (← (lev2 n').truth x.1) = false then return .inr x.2
      else
        let found ← ownHandlers (lev2 n') n' .rcd x.1 x.2
        if (← (lev2 n').truth (← (lev2 n').attr "propagate" x.1)) = false then return .inr found else return .inl (← (lev2 n').attr "parent" x.1, found)) n (ofPar p, k) ({ c with got := g }, i) =
      (.ok (k + l.length), ({ c with got := g ++ l.filter fun x => decide (c.hlev x ≤ c.rlev) }, i')) := by
  intro m; induction m with
  | zero => intro p l h; cases h
  | succ m ih =>
    intro p l h n n' hn hh g i k; obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    unfold whileX
    cases p with
    | none => unfold callW at h; cases h; refine ⟨i, ?_⟩; simp only [List.filter_nil, List.append_nil, List.length_nil]; refine Eq.trans (bOk (a := .inr k) (s' := ({ c with got := g }, i)) rfl) ?_; simp; rfl
    | some r =>
      unfold callW at h
      obtain ⟨i1, own⟩ := own_run (n := n') (c.hs r) { c with got := g } i r rfl (hh r) k
      by_cases e : c.prop r = true
      · rw [ite_eq_left e] at h; obtain ⟨l', hl, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨i2, q⟩ := ih _ l' hl n n' (by omega) hh (g ++ (c.hs r).filter fun x => decide (c.hlev x ≤ c.rlev)) i1 (k + (c.hs r).length)
        refine ⟨i2, ?_⟩
        refine Eq.trans (bOk (a := .inl (ofPar (upOf c r), k + (c.hs r).length)) (s' := ({ c with got := g ++ (c.hs r).filter fun x => decide (c.hlev x ≤ c.rlev) }, i1)) ?_) ?_
        · stp; refine Eq.trans (bOk own) ?_
          stp
          refine Eq.trans (bOk (a := c.prop r) (s' := ({ c with got := g ++ (c.hs r).filter fun x => decide (c.hlev x ≤ c.rlev) }, i1)) rfl) ?_
          rw [e]; rfl
        · refine q.trans ?_; rw [List.filter_append, List.append_assoc, List.length_append]; refine Prod.ext (congrArg Except.ok ?_) rfl; omega
      · rw [ite_eq_right e] at h; cases h; refine ⟨i1, ?_⟩
        refine Eq.trans (bOk (a := .inr (k + (c.hs r).length)) (s' := ({ c with got := g ++ (c.hs r).filter fun x => decide (c.hlev x ≤ c.rlev) }, i1)) ?_) rfl
        stp; refine Eq.trans (bOk own) ?_
        stp
        refine Eq.trans (bOk (a := c.prop r) (s' := ({ c with got := g ++ (c.hs r).filter fun x => decide (c.hlev x ≤ c.rlev) }, i1)) rfl) ?_
        rw [Bool.not_eq_true] at e; rw [e]; rfl
theorem last_run (c : C) (i : Its) (r : Ref) (n : Nat) : noHandlers (lev2 n) (.log r) .rcd (c, i) = (.ok (), (give c [], i)) := by
  rcases c with ⟨D, keys, par, lev, prop, dis, hs, hlev, cache, off, got, rlev, gone, last⟩
  cases last with
  | none => unfold give; simp only [ite_true, Option.toList, List.filter_nil, List.append_nil]; rfl
  | some k =>
    unfold give; simp only [ite_true, Option.toList]
    unfold noHandlers nowIs now
    refine Eq.trans (bOk (a := true) rfl) ?_
    rw [ite_eq_left rfl]; stp; stp; stp
    refine Eq.trans (bOk (a := decide (hlev k ≤ rlev)) rfl) ?_
    by_cases d : hlev k ≤ rlev
    · rw [decide_eq_true d, ite_eq_left rfl, List.filter_cons, ite_eq_left (decide_eq_true d)]; rfl
    · simp only [List.filter_cons, List.filter_nil, d, decide_false, Bool.false_eq_true, ite_false, List.append_nil]; rfl
/-- The body of `callHandlers` gives the record to the handlers of `give`. -/
theorem call_run {c : C} {r : Ref} {l : List Nat} (h : callW c (size r + 2) (some r) = some l) (i : Its) {n : Nat} (hn : size r + 2 ≤ n) (hh : ∀ r, (c.hs r).length < n) :
    ∃ i', callHandlers (lev2 n) n (.log r, .rcd) (c, i) = (.ok (), (give c l, i')) := by
  obtain ⟨i', q⟩ := up_run (c := c) _ (some r) l h n n hn hh c.got i 0
  refine ⟨i', ?_⟩; unfold callHandlers upHandlers
  refine Eq.trans (bOk q) ?_
  cases l with
  | cons x l => rw [ite_eq_right (by simp; omega)]; unfold give; rw [ite_eq_right (by simp)]; rfl
  | nil =>
    rw [ite_eq_left (by simp)]; simp only [List.filter_nil, List.append_nil]; exact last_run c i' r n

/-! ### All acts -/

/-- An act by the body of the function that a program calls; `logger.disabled = b` is an assignment. An act with a logger that is not there does nothing. -/
def body (n : Nat) (a : Act) : LM Unit := fun s => match a with
  | .get t => (do let _ ← getLogger_ (lev2 n) (.mgr, .str t) : LM Unit) s
  | .level r l => if Has s.1 r then loggerSetLevel (lev2 n) (.log r, .int l) s else (.ok (), s)
  | .off l => disable (lev2 n) (some (.int l)) s
  | .disabled r b => (.ok (), (act s.1 (.disabled r b), s.2))
  | .query r l => if Has s.1 r then (do let _ ← isEnabledFor (lev2 n) (.log r, .int l) : LM Unit) s else (.ok (), s)
def bodies (n : Nat) : List Act → LM Unit
  | [] => pure ()
  | a :: l => do body n a; bodies n l
/-- With enough passes for the loops, the bodies raise nothing and leave the state of `acts`. -/
theorem bodies_run : ∀ (l : List Act) (c : C), GoodActs l → Inv c ∧ Kept c → ∃ N, ∀ n, N ≤ n → ∀ i, ∃ i', bodies n l (c, i) = (.ok (), (acts l c, i'))
  | [], c, _, _ => ⟨0, fun _ _ i => ⟨i, rfl⟩⟩
  | a :: l, c, hg, h => by
    have h1 := acts_inv [a] c (fun t ht => hg t (by rw [List.mem_singleton] at ht; rw [ht]; exact List.mem_cons_self)) h
    obtain ⟨N, hN⟩ := bodies_run l (act c a) (fun t ht => hg t (List.mem_cons_of_mem _ ht)) h1
    have one : ∃ M, ∀ n, M ≤ n → ∀ i, ∃ i', body n a (c, i) = (.ok (), (act c a, i')) := by
      cases a with
      | get t => exact ⟨t.length + (oldKids c t).length + 2, fun n hn i => by
          obtain ⟨i', e⟩ := getLogger_run h.1 i t (n := n) (by omega) (by omega); exact ⟨i', Eq.trans (bOk e) rfl⟩⟩
      | level r l => exact ⟨c.keys.length + 1, fun n hn i => by
          unfold body act; dsimp only; split
          · exact setLevel_run c i r l (by omega)
          · exact ⟨i, rfl⟩⟩
      | off l => exact ⟨c.keys.length + 1, fun n hn i => disable_run c i l (by omega)⟩
      | disabled r b => exact ⟨0, fun n _ i => ⟨i, rfl⟩⟩
      | query r l => exact ⟨size r + 2, fun n hn i => by
          unfold body act; dsimp only; split
          · rename_i hr
            have : (asked c r l).1 = some (!c.dis r && (decide (c.off < l) && decide (eff c r ≤ l))) := by
              unfold asked; split
              · rename_i e; rw [e]; rfl
              · rename_i e; rw [Bool.not_eq_true] at e; split
                · rename_i b hb; rw [(h.2 r l b hb).2, e]; rfl
                · rw [plainAns_eq h.1 hr]
            exact ⟨i, Eq.trans (bOk (enabled_run this hn)) rfl⟩
          · exact ⟨i, rfl⟩⟩
    obtain ⟨M, hM⟩ := one
    refine ⟨N + M, fun n hn i => ?_⟩
    obtain ⟨i1, e1⟩ := hM n (by omega) i; obtain ⟨i2, e2⟩ := hN n (by omega) i1
    exact ⟨i2, Eq.trans (bOk e1) e2⟩
/-- The first state: no logger but the root, whose level is WARNING -/
theorem start : Inv {} ∧ Kept {} := ⟨inv_new, fun _ _ _ h => (nomatch h)⟩
/-- By the bodies: after any acts with good names, `isEnabledFor` with its cache says whether the logger is enabled, the level is over `disable`, and it is at or above the level of the first logger from this one up, by the names, that has one. -/
def EnabledLaw : Prop := ∀ l, GoodActs l → ∀ r, Has (acts l {}) r → ∀ m : Int, ∃ N, ∀ n, N ≤ n → ∀ i, ∃ i' i'', bodies n l ({}, i) = (.ok (), (acts l {}, i')) ∧
  (isEnabledFor (lev2 n) (.log r, .int m) (acts l {}, i')).1 = .ok (.bool (!(acts l {}).dis r && (decide ((acts l {}).off < m) && decide (eff (acts l {}) r ≤ m)))) ∧
  (isEnabledFor (lev2 n) (.log r, .int m) (acts l {}, i')).2.2 = i''
theorem enabledLaw_proven : EnabledLaw := fun l hg r hr m => by
  obtain ⟨N, h⟩ := bodies_run l {} hg start
  refine ⟨N + size r + 2, fun n hn i => ?_⟩
  obtain ⟨i', e⟩ := h n (by omega) i
  exact ⟨i', _, e, congrArg Prod.fst (enabled_run (cacheLaw_good.2 l hg r hr m) (by omega)), rfl⟩
/-- By the bodies: after any acts with good names, and with any handlers, levels and `propagate`, `callHandlers` gives the record to the handlers of the loggers from this one up, by the names, as far as the first that does not propagate: in this
order, each as often as it is in the lists, and those only whose level is at or below that of the record. If these lists are all empty, `lastResort` has the record if its level is so. -/
def ReachLaw : Prop := ∀ l, GoodActs l → ∀ r, Has (acts l {}) r → ∀ (prop : Ref → Bool) (hs : Ref → List Nat) (hlev : Nat → Int) (rlev : Int) (last : Option Nat) (B : Nat), (∀ r, (hs r).length ≤ B) →
  let c : C := { acts l {} with prop, hs, hlev, rlev, last }
  ∃ N, ∀ n, N ≤ n → ∀ i, ∃ i', callHandlers (lev2 n) n (.log r, .rcd) (c, i) = (.ok (), (give c (reach c (chain c.D r)), i'))
theorem reachLaw_proven : ReachLaw := fun l hg r hr prop hs hlev rlev last B hB => by
  intro c
  have h := (acts_inv l {} hg start).1
  have hc : Inv c := ⟨h.par, h.held, h.kids, h.keys⟩
  exact ⟨size r + 2 + B + 1, fun n hn i => call_run (callW_eq hc _ r (Nat.le_refl _) hr _ (Nat.le_refl _)) i (by omega) fun r => by have := hB r; show (hs r).length < n; omega⟩
/-- By the bodies: `r.x` and then `r`; the parent of `r.x` is the root after both. -/
theorem body_rx : ((bodies 9 [.get (cs "r.x"), .get (cs "r")] ({}, (fun _ => [], 0))).2.1.par (cs "r.x"), (bodies 9 [.get (cs "r.x"), .get (cs "r")] ({}, (fun _ => [], 0))).2.1.D (cs "r")) = (some none, .log) := by decide +kernel
/-- By the bodies: the stale answer of `cacheLaw_refuted` -/
def staleActs : List Act := [.get (cs "p"), .level (some (cs "p")) 10, .get (cs "p..q"), .query (some (cs "p..q")) 10, .get (cs "p.")]
theorem body_stale : (bodies 9 staleActs ({}, (fun _ => [], 0))).2.1.cache (some (cs "p..q")) 10 = some false ∧ plainAns (bodies 9 staleActs ({}, (fun _ => [], 0))).2.1 (some (cs "p..q")) 10 = some true := by decide +kernel
end PyLean.TextLibs.Lg
