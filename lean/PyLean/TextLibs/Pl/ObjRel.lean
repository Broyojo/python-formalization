import PyLean.TextLibs.Pl.ObjName

/-! `parents`, `relative_to` and `is_relative_to` in the outside of Pl/Obj.lean -/

namespace PyLean.TextLibs.Pl.Obj

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)
open PyLean.TextLibs.Pl.Text (cut joinT dots splitroot sepOf Parts parse show_ nameOf parentOf parentsOf)

/-- The object `j` is what `p.parents` gives for a path with the parts `p`. -/
def IsPars (s : PS) (j : Nat) (o : Ob) (p : Parts) : Prop := s.pars[j]? = some ⟨o, p.1, p.2.1, p.2.2⟩
/-- `m` gives from the state `s1` a value with `Q`, and what was there in `s` stays: the body has an object of its own that it changes. -/
def Fr (E : Env) (s : PS) {α : Type} (m : PM α) (s1 : PS) (Q : α → PS → Prop) : Prop := ∃ a s', m s1 = (.ok a, s') ∧ Le E s s' ∧ Q a s'

section
variable {E : Env} {W : World PS Ob} {α β : Type} {s s1 : PS} {w : Bool} {i : Nat} {raw : List T}

theorem Fr.val {m : PM α} {f : α → PM β} {v : α} {Q : β → PS → Prop} (h : Val E m s1 v) (l : Le E s s1) (k : ∀ s2, Le E s1 s2 → Le E s s2 → Fr E s (f v) s2 Q) : Fr E s (m >>= f) s1 Q := by
  obtain ⟨a, s2, e, l2, rfl⟩ := h; obtain ⟨b, s3, e', r⟩ := k s2 l2 (l.trans l2); exact ⟨b, s3, by rw [bind_run, e]; exact e', r⟩
theorem Fr.step {m m' : PM α} {s2 : PS} {Q : α → PS → Prop} (e : m s1 = m' s2) (k : Fr E s m' s2 Q) : Fr E s m s1 Q := by
  obtain ⟨a, t, e', r⟩ := k; exact ⟨a, t, e.trans e', r⟩
theorem Fr.done {v : α} {Q : α → PS → Prop} (l : Le E s s1) (q : Q v s1) : Fr E s (pure v) s1 Q := ⟨v, s1, rfl, l, q⟩

/-- Setting an attribute of a new _PathParents object -/
theorem set_pars {n : String} {v : Ob} {j : Nat} {f : Pars → Pars} {r : Pars} (F : Unit → PM β)
    (e : (step E W).setattr n (.parents j) v s1 = (.ok (), { s1 with pars := s1.pars.modify j f })) (h : s1.pars[j]? = some r) (hj : s.pars.length ≤ j) (l : Le E s s1) :
    ∃ s2, ((step E W).setattr n (.parents j) v >>= F) s1 = F () s2 ∧ s2.pars[j]? = some (f r) ∧ Le E s s2 := by
  refine ⟨{ s1 with pars := s1.pars.modify j f }, by rw [bind_run, e], by simp [h], ⟨l.paths, l.blank, fun k x a => ?_, l.cells, l.its⟩⟩
  have : j ≠ k := by have := getElem_lt a; omega
  rw [keep_modify, ite_eq_right this]; exact l.pars k x a
theorem c_pars (D : Deep E 3 W) (h : Is E s w i raw) : To E (W.call "_PathParents(_)" [.path w i]) s fun a s' => ∃ j, a = .parents j ∧ IsPars s' j (.path w i) (pts w raw) := by
  obtain ⟨W, rfl, D⟩ := D
  have l0 : Le E s { s with pars := s.pars ++ [{}] } := ⟨fun _ _ _ h => h, fun _ _ h => h, .app _ _, .refl _, .refl _⟩
  show Fr E s (do parentsInit W (.parents s.pars.length, .path w i); pure (Ob.parents s.pars.length)) { s with pars := s.pars ++ [{}] } _
  have A1 := fun s (h : Is E s w i raw) => a_drive (s := s) D h
  have A2 := fun s (h : Is E s w i raw) => a_root (s := s) D h
  have A3 := fun s (h : Is E s w i raw) => a_tail (s := s) D h
  obtain ⟨W', rfl⟩ := D.one
  unfold parentsInit; dsimp only; rw [bb]
  have S := fun (β : Type) (n : String) (v : Ob) (f : Pars → Pars) (r : Pars) (s1 : PS) (F : Unit → PM β) => set_pars (E := E) (W := W') (n := n) (v := v) (f := f) (r := r) (s := s) (s1 := s1) (j := s.pars.length) F
  obtain ⟨s2, e2, h2, l2⟩ := S Ob "_path" (.path w i) (fun r => { r with path := .path w i }) _ _ (fun _ => _) rfl (by simp; rfl) (Nat.le_refl _) l0
  refine Fr.step e2 ?_
  rw [bb]; refine Fr.val (A1 _ (h.le l2)) l2 fun s3 l3 l3' => ?_
  rw [bb]
  obtain ⟨s4, e4, h4, l4⟩ := S Ob "_drv" (.str (pts w raw).1) (fun r => { r with drv := (pts w raw).1 }) _ _ (fun _ => _) rfl (l3.pars _ _ h2) (Nat.le_refl _) l3'
  refine Fr.step e4 ?_
  rw [bb]; refine Fr.val (A2 _ (h.le l4)) l4 fun s5 l5 l5' => ?_
  rw [bb]
  obtain ⟨s6, e6, h6, l6⟩ := S Ob "_root" (.str (pts w raw).2.1) (fun r => { r with root := (pts w raw).2.1 }) _ _ (fun _ => _) rfl (l5.pars _ _ h4) (Nat.le_refl _) l5'
  refine Fr.step e6 ?_
  rw [bb]; refine Fr.val (A3 _ (h.le l6)) l6 fun s7 l7 l7' => ?_
  obtain ⟨s8, e8, h8, l8⟩ := S Ob "_tail" (.lst (ofT (pts w raw).2.2)) (fun r => { r with tail := strs (ofT (pts w raw).2.2) }) _ _ (fun _ => _) rfl (l7.pars _ _ h6) (Nat.le_refl _) l7'
  refine Fr.step e8 ?_
  refine Fr.done l8 ⟨_, rfl, h8.trans ?_⟩
  rw [strs_ofT]
theorem a_parents (D : Deep E 5 W) (h : Is E s w i raw) : To E (W.attr "parents" (.path w i)) s fun a s' => ∃ j, a = .parents j ∧ IsPars s' j (.path w i) (pts w raw) := by
  obtain ⟨_, rfl, D⟩ := D; exact c_pars (D.to (by decide)) h
theorem IsPars.le {s' : PS} {j : Nat} {o : Ob} {p : Parts} (h : IsPars s j o p) (l : Le E s s') : IsPars s' j o p := l.pars j _ h
section
variable {j : Nat} {o : Ob} {p : Parts}
theorem p_attr {n : String} {g : Pars → Ob} (h : IsPars s j o p) (e : (step E W).attr n (.parents j) s = match s.pars[j]? with | some r => (.ok (g r), s) | none => (.error .out, s)) :
    Val E ((step E W).attr n (.parents j)) s (g ⟨o, p.1, p.2.1, p.2.2⟩) := ⟨_, s, by rw [e, h], .refl _, rfl⟩
theorem p_get {n : String} {g : Pars → PM Ob} {g' : Pars → Ob} (hg : ∀ r, g r = pure (g' r)) : (do match (← getS).pars[j]? with | some r => g r | none => wrong : PM Ob) s = match s.pars[j]? with | some r => (.ok (g' r), s) | none => (.error .out, s) := by
  rw [bind_run]; show (match s.pars[j]? with | some r => g r | none => wrong) s = _
  cases s.pars[j]? with
  | none => rfl
  | some r => dsimp only; rw [hg]; rfl
theorem p_path (h : IsPars s j o p) : Val E ((step E W).attr "_path" (.parents j)) s o := p_attr (g := Pars.path) h (p_get (n := "") (g' := Pars.path) fun _ => rfl)
theorem p_drv (h : IsPars s j o p) : Val E ((step E W).attr "_drv" (.parents j)) s (.str p.1) := p_attr (g := fun r => .str r.drv) h (p_get (n := "") (g' := fun r => .str r.drv) fun _ => rfl)
theorem p_root (h : IsPars s j o p) : Val E ((step E W).attr "_root" (.parents j)) s (.str p.2.1) := p_attr (g := fun r => .str r.root) h (p_get (n := "") (g' := fun r => .str r.root) fun _ => rfl)
theorem p_tail (h : IsPars s j o p) : Val E ((step E W).attr "_tail" (.parents j)) s (.lst (ofT p.2.2)) := p_attr (g := fun r => .lst (ofT r.tail)) h (p_get (n := "") (g' := fun r => .lst (ofT r.tail)) fun _ => rfl)
theorem p_len (D : Deep E 1 W) (h : IsPars s j o p) : Val E (W.num "len(_)" [.parents j]) s (p.2.2.length : Int) := by
  obtain ⟨_, rfl, _, rfl⟩ := D
  refine vb (p_tail h) fun s1 _ => ?_
  prim []; exact val_pure _
/-- The first `n` names of a path are the names of a path. -/
theorem real_take {p : Parts} (h : Text.Real w p) (n : Nat) : parse w (show_ w (p.1, p.2.1, p.2.2.take n)) = (p.1, p.2.1, p.2.2.take n) := by
  cases w
  · obtain ⟨t, rfl⟩ := h; have h := Text.parse_px t; exact Text.parse_show ⟨h.1, h.2.1, fun n m => h.2.2 n (List.mem_of_mem_take m)⟩
  · have n' := Text.real_names h; obtain ⟨t, rfl⟩ := h
    exact Text.win_good t _ (fun a m => n' a (List.mem_of_mem_take m)) fun e => by rw [e]; exact List.take_nil
/-- `parents[k]` for `0 <= k`: the path without its last `k + 1` names, or IndexError -/
theorem parentsItem_run (D : Deep E 8 W) (hr : Text.Real w p) (h : IsPars s j (.path w i) p) (k : Nat) : match (parentsOf p)[k]? with
    | some q => Gives E (parentsItem W (.parents j, .int k)) s w q
    | none => Er E (parentsItem W (.parents j, .int k)) s (.exc "IndexError" [.int k]) := by
  have L := fun s h => p_len (s := s) (E := E) (o := .path w i) (p := p) (j := j) (D.to (by decide)) h
  have C := fun s q hq v hv => c_fromParts (s := s) (i := i) (w := w) D (q := q) hq (v := v) hv
  obtain ⟨W', rfl⟩ := D.one
  unfold parentsItem; prim []
  have hk : (parentsOf p)[k]? = if k < p.2.2.length then some (p.1, p.2.1, p.2.2.take (p.2.2.length - k - 1)) else none := by
    unfold parentsOf; rw [List.getElem?_map]; by_cases c : k < p.2.2.length
    · rw [ite_eq_left c, List.getElem?_range c]; rfl
    · rw [ite_eq_right c, List.getElem?_eq_none (by simpa using c)]; rfl
  rw [hk]
  by_cases c : k < p.2.2.length
  · rw [ite_eq_left c]; dsimp only
    refine vb (L _ h) fun s1 l1 => ?_
    have h := h.le l1
    have c1 : decide ((k : Int) ≥ (p.2.2.length : Int)) = false := by simp; omega
    prim [c1]
    refine vb (L _ h) fun s2 l2 => ?_
    have h := h.le l2
    have c2 : decide ((k : Int) < -(p.2.2.length : Int)) = false := by simp
    have c3 : decide ((k : Int) < 0) = false := by simp
    prim [c2, c3]
    refine vb (p_path h) fun s3 l3 => ?_
    have h := h.le l3
    refine vb (p_drv h) fun s4 l4 => ?_
    have h := h.le l4
    refine vb (p_root h) fun s5 l5 => ?_
    have h := h.le l5
    refine vb (p_tail h) fun s6 l6 => ?_
    prim [ofT_upTo]
    have e : upTo p.2.2 (-(k : Int) - 1) = p.2.2.take (p.2.2.length - k - 1) := by
      unfold upTo at_; rw [ite_eq_left (by omega)]; congr 1; omega
    rw [e]; exact C _ (p.1, p.2.1, p.2.2.take (p.2.2.length - k - 1)) (real_take hr _) _ (.inl rfl)
  · rw [ite_eq_right c]; dsimp only
    refine ve (L _ h) fun s1 l1 => ?_
    have c1 : decide ((k : Int) ≥ (p.2.2.length : Int)) = true := by simp; omega
    prim [c1]; exact er_raise _

/-! ### Comparing -/

/-- `a == b` for two paths by their parts -/
def eqP (E : Env) (w : Bool) (p : Parts) (w' : Bool) (q : Parts) : Bool := norm E w p == norm E w' q && w == w'
theorem eqS_run {w' : Bool} {i' : Nat} {raw' : List T} (D : Deep E 4 W) (h : Is E s w i raw) (h' : Is E s w' i' raw') : Val E (eqS W (.path w i) (.path w' i')) s (.bool (eqP E w (pts w raw) w' (pts w' raw'))) := by
  unfold eqS; exact vb (pureEq_run D h h') fun s1 _ => val_pure _
theorem c_eq {w' : Bool} {i' : Nat} {raw' : List T} (D : Deep E 5 W) (h : Is E s w i raw) (h' : Is E s w' i' raw') : Val E (W.call "_ == _" [.path w i, .path w' i']) s (.bool (eqP E w (pts w raw) w' (pts w' raw'))) := by
  obtain ⟨_, rfl, D⟩ := D; exact eqS_run D h h'
theorem t_eq {w' : Bool} {i' : Nat} {raw' : List T} (D : Deep E 5 W) (h : Is E s w i raw) (h' : Is E s w' i' raw') : Val E (W.test "_ == _" [.path w i, .path w' i']) s (eqP E w (pts w raw) w' (pts w' raw')) := by
  obtain ⟨_, rfl, D⟩ := D; exact vb (eqS_run D h h') fun s1 _ => val_pure _

/-- `x in p.parents` -/
theorem inParents_run {jx : Nat} {rx : List T} (D : Deep E 8 W) (hr : Text.Real w p) (h : IsPars s j (.path w i) p) (hx : Is E s w jx rx) :
    Val E (inParents W (.path w jx) j) s ((parentsOf p).any fun q => eqP E w q w (pts w rx)) := by
  have e0 : (s.pars[j]?.map (·.tail.length)).getD 0 = p.2.2.length := by rw [h]; rfl
  have len : (parentsOf p).length = p.2.2.length := by unfold parentsOf; simp
  unfold inParents
  refine To.step (s' := s) (m' := whileX W _ (p.2.2.length + 1) 0) (by rw [bind_run]; show whileX W _ ((s.pars[j]?.map (·.tail.length)).getD 0 + 1) 0 s = _; rw [e0]) (.refl _) ?_
  have key : ∀ m k s', Le E s s' → k + m = (parentsOf p).length → Val E (whileX W (fun (k : Nat) => do
    match ← tryX (do let v ← parentsItem W (.parents j, .int k); pure (some v)) (on W "IndexError" fun _ => pure none) with
    | none => return .inr false
    | some v =>
      if W.same v (.path w jx) = true then return .inr true else
      if (← truthS (← eqS W v (.path w jx))) = true then return .inr true else return .inl (k + 1)) (m + 1) k) s' (((parentsOf p).drop k).any fun q => eqP E w q w (pts w rx)) := by
    intro m; induction m with
    | zero =>
      intro k s' l hk
      have I := parentsItem_run (E := E) D hr (h.le l) k
      rw [List.getElem?_eq_none (by omega)] at I
      rw [List.drop_eq_nil_of_le (by omega)]
      unfold whileX; rw [bb]
      have : ∀ e, on W "IndexError" (fun _ => (pure none : PM (Option Ob))) (.exc "IndexError" e) = some (pure none) := fun e => by obtain ⟨W', rfl⟩ := D.one; rfl
      refine vb (v := none) (Er.try_ (Er.first I) (this _) fun s1 _ => val_pure _) fun s1 l1 => ?_
      exact val_pure _
    | succ m ih =>
      intro k s' l hk
      have hlt : k < (parentsOf p).length := by omega
      have I := parentsItem_run (E := E) D hr (h.le l) k
      rw [List.getElem?_eq_getElem hlt] at I
      rw [List.drop_eq_getElem_cons hlt, List.any_cons]
      unfold whileX; rw [bb]
      refine To.bind (Q := fun a s1 => ∃ v, a = some v ∧ IsP E s1 w v (parentsOf p)[k]) (To.try_ (I.bind fun a s1 l1 q => to_pure ⟨a, rfl, q⟩)) fun a s1 l1 ⟨v, e, i1, r1, e1, h1, h1'⟩ => ?_
      subst e e1; dsimp only
      have hx1 := (hx.le l).le l1
      by_cases c : i1 = jx
      · have : W.same (.path w i1) (.path w jx) = true := by obtain ⟨W', rfl⟩ := D.one; show (i1 == jx) = true; simpa using c
        rw [ite_eq_left this]
        have : (parentsOf p)[k] = pts w rx := by
          subst c; obtain ⟨a, a1, a2⟩ := h1; obtain ⟨b, b1, b2⟩ := hx1; rw [a1] at b1; cases b1
          rw [← h1', Option.some.inj (a2.raws.symm.trans b2.raws)]
        rw [this]; unfold eqP; rw [beq_self_eq_true, beq_self_eq_true]; exact val_pure _
      · have : ¬W.same (.path w i1) (.path w jx) = true := by obtain ⟨W', rfl⟩ := D.one; show ¬(i1 == jx) = true; simpa using c
        rw [ite_eq_right this, bb]
        refine vb (eqS_run (D.to (by decide)) h1 hx1) fun s2 l2 => ?_
        have : ∀ b, truthS (.bool b) = pure b := fun _ => rfl
        rw [this, h1', bb, pb]
        cases eqP E w (parentsOf p)[k] w (pts w rx) with
        | true => exact val_pure _
        | false => exact ih (k + 1) s2 ((l.trans l1).trans l2) (by omega)
  have := key p.2.2.length 0 s (.refl _) (by omega)
  rwa [List.drop_zero] at this
theorem t_in {jx : Nat} {rx : List T} (D : Deep E 9 W) (hr : Text.Real w p) (h : IsPars s j (.path w i) p) (hx : Is E s w jx rx) :
    Val E (W.test "_ in _" [.path w jx, .parents j]) s ((parentsOf p).any fun q => eqP E w q w (pts w rx)) := by
  obtain ⟨_, rfl, D⟩ := D; exact inParents_run D hr h hx

/-! ### `is_relative_to` -/

/-- The argument `other`: a text, or a path of the same flavour; and the texts of the path made of it -/
def Oth (E : Env) (s : PS) (w : Bool) (o : Ob) (r : List T) : Prop := (∃ t, o = .str t ∧ r = [t]) ∨ ∃ i, o = .path w i ∧ Is E s w i r
theorem asPath_run {o : Ob} {r : List T} (D : Deep E 6 W) (h : Oth E s w o r) : New E (asPath W (.path w i) o) s w r := by
  have C := fun a r h => c_segs1 (E := E) (s := s) (w := w) (i := i) D (a := a) (r := r) h
  obtain ⟨W', rfl⟩ := D.one
  unfold asPath
  rcases h with ⟨t, rfl, rfl⟩ | ⟨k, rfl, h⟩
  · prim []; exact C _ _ (.str t .nil)
  · prim []; exact to_pure ⟨k, rfl, h⟩
/-- `q == p or q in p.parents`, by the parts -/
def under (E : Env) (w : Bool) (p q : Parts) : Bool := eqP E w q w p || (parentsOf p).any fun x => eqP E w x w q
theorem isRelativeTo_run {o : Ob} {r : List T} (D : Deep E 9 W) (h : Is E s w i raw) (ho : Oth E s w o r) : Val E (isRelativeTo W (.path w i, o)) s (.bool (under E w (pts w raw) (pts w r))) := by
  unfold isRelativeTo under
  refine To.bind (asPath_run (D.to (by decide)) ho) fun a s1 l1 ⟨k, e, hk⟩ => ?_
  subst e
  have h := h.le l1
  refine vb (c_eq (D.to (by decide)) hk h) fun s2 l2 => ?_
  have h := h.le l2
  have hk := hk.le l2
  have P := a_parents (D.to (by decide : 5 ≤ 9)) h
  have I := fun s j a b => t_in (E := E) (s := s) (i := i) (jx := k) (rx := r) (j := j) D (pts_real w raw) a b
  obtain ⟨W', rfl⟩ := D.one
  prim []
  cases eqP E w (pts w r) w (pts w raw) with
  | true => prim []; exact val_pure _
  | false =>
    prim []
    refine P.bind fun a s3 l3 ⟨j, e, hj⟩ => ?_
    subst e
    exact vb (I _ _ hj (hk.le l3)) fun s4 _ => val_pure _
end
end
end PyLean.TextLibs.Pl.Obj
