import PyLean.TextLibs.Lf.SetLaw

/-! After a full configuration the loggers that it names are enabled, and of the others only those below a named one keep what they were. -/

set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lf

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (now)
open PyLean.TextLibs.Op (over)
open PyLean.TextLibs.Lh (tryX_ok do_run ite_run)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

theorem leT_total : ∀ a b : T, (leT a b || leT b a) = true
  | [], b => by simp [leT]
  | a :: x, [] => by simp [leT]
  | a :: x, b :: y => by
    have := leT_total x y
    simp only [leT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact .inl (.inl h)
    · subst h; rcases this with h | h
      · exact .inl (.inr ⟨rfl, h⟩)
      · exact .inr (.inr ⟨rfl, h⟩)
    · exact .inr (.inl h)
theorem leT_trans : ∀ a b c : T, leT a b = true → leT b c = true → leT a c = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [leT] at h
  | _ :: _, _ :: _, [], _, h => by simp [leT] at h
  | a :: x, b :: y, c :: z, h, h' => by
    simp only [leT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h h' ⊢
    rcases h with h | ⟨h, k⟩ <;> rcases h' with h' | ⟨h', k'⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨by omega, leT_trans x y z k k'⟩
theorem leT_antisymm : ∀ a b : T, leT a b = true → leT b a = true → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [leT] at h
  | _ :: _, [], h, _ => by simp [leT] at h
  | a :: x, b :: y, h, h' => by
    simp only [leT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h h'
    rcases h with h | ⟨h, k⟩ <;> rcases h' with h' | ⟨h', k'⟩
    · omega
    · omega
    · omega
    · rw [h, leT_antisymm x y k k']
theorem leT_prefix : ∀ a q : T, leT a (a ++ q) = true
  | [], _ => rfl
  | a :: x, q => by simp [leT, leT_prefix x q]

/-- The name goes on after `p` with a dot: a logger below `p`. -/
def child (p x : T) : Bool := decide (x.take (p.length + 1) = p ++ [46])
theorem child_iff (p x : T) : child p x = true ↔ ∃ q, x = p ++ 46 :: q := by
  unfold child; rw [decide_eq_true_eq]
  constructor
  · intro h; exact ⟨x.drop (p.length + 1), by have := List.take_append_drop (p.length + 1) x; rw [h] at this; simpa using this.symm⟩
  · rintro ⟨q, rfl⟩
    have : p ++ 46 :: q = (p ++ [46]) ++ q := by simp
    rw [this]; exact List.take_left' (by simp)
/-- What `takeOut` does with the two lists -/
def S.out (s : S) (t : T) : S := if t ∈ s.ex then { s with ch := s.ch ++ (s.ex.drop (s.ex.idxOf t + 1)).filter (child t), ex := s.ex.erase t } else s
theorem split_at {l : List T} {t : T} (h : t ∈ l) : ∃ a b, l = a ++ t :: b ∧ t ∉ a ∧ l.drop (l.idxOf t + 1) = b ∧ l.erase t = a ++ b := by
  obtain ⟨a, b, e, h'⟩ := List.eq_append_cons_of_mem h
  refine ⟨a, b, e, h', ?_, ?_⟩
  · subst e
    have : List.idxOf t (a ++ t :: b) = a.length := by rw [List.idxOf_append, if_neg h']; simp
    rw [this]
    have : a ++ t :: b = (a ++ [t]) ++ b := by simp
    rw [this]; exact List.drop_left' (by simp)
  · subst e; rw [List.erase_append_right _ h', List.erase_cons_head]
section
variable (P : Conf) (n : Nat)
/-- The loop over the places after the name -/
theorem below_run (t : T) (s : S) (body : Z → M S Z (Z ⊕ Unit))
    (hb : ∀ (i : Nat) (c : List T), body (.int i) { s with ch := c } = if h : i < s.ex.length then (.ok (.inl (.int ((i : Int) + 1))), { s with ch := if child t s.ex[i] = true then c ++ [s.ex[i]] else c }) else (.ok (.inr ()), { s with ch := c })) :
    ∀ (k i m : Nat) (c : List T), s.ex.length - i = k → k < m → whileX (setW2 P n) body m (.int i) { s with ch := c } = (.ok (), { s with ch := c ++ (s.ex.drop i).filter (child t) })
  | 0, i, m, c, hk, hm => by
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have := hb i c; rw [dif_neg (by omega)] at this
    unfold whileX; simp only [bind_run, this, pure_run]; rw [List.drop_eq_nil_of_le (by omega)]; simp
  | k + 1, i, m, c, hk, hm => by
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hi : i < s.ex.length := by omega
    have := hb i c; rw [dif_pos hi] at this
    have ih := below_run t s body hb k (i + 1) m (if child t s.ex[i] = true then c ++ [s.ex[i]] else c) (by omega) (by omega)
    unfold whileX; refine (bind_ok this).trans (ih.trans ?_)
    rw [List.drop_eq_getElem_cons hi, List.filter_cons]
    by_cases h : child t s.ex[i] = true <;> simp [h]
theorem takeOut_run (t : T) (s : S) (h : s.ex.length < n) : takeOut (setW2 P n) n .exL .nil (.str t) s = (.ok (), s.out t) := by
  have h1 : isIn (setW2 P n) (.str t) .exL s = (.ok (decide (t ∈ s.ex)), s) := rfl
  have h2 : (setW2 P n).call "_.index(_)" [.exL, .str t] s = (.ok (.int (s.ex.idxOf t)), s) := rfl
  have h3 : (setW2 P n).call "_ + _" [.int (s.ex.idxOf t), (setW2 P n).int 1] s = (.ok (.int ((s.ex.idxOf t : Int) + 1)), s) := rfl
  have h4 : (setW2 P n).call "_ + _" [.str t, (setW2 P n).s "."] s = (.ok (.str (t ++ [46])), s) := rfl
  have h5 : (setW2 P n).num "len(_)" [.str (t ++ [46])] s = (.ok ((t ++ [46]).length), s) := rfl
  have h6 : (setW2 P n).num "len(_)" [.exL] s = (.ok s.ex.length, s) := rfl
  have h7 (s : S) : do_ (setW2 P n) "_.remove(_)" [.exL, .str t] s = (.ok (), { s with ex := s.ex.erase t }) := rfl
  unfold takeOut S.out
  refine (bind_ok h1).trans ?_
  by_cases ht : t ∈ s.ex
  · rw [if_pos (decide_eq_true ht), if_pos ht]
    refine (bind_ok h2).trans ((bind_ok h3).trans ((bind_ok h4).trans ((bind_ok h5).trans ((bind_ok h6).trans ((bind_ok (below_run P n t s _ ?_ (s.ex.length - (s.ex.idxOf t + 1)) (s.ex.idxOf t + 1) n s.ch rfl (by omega))).trans (h7 _))))))
    intro i c
    have b1 : (setW2 P n).test "_ < _" [.int i, (setW2 P n).int s.ex.length] { s with ch := c } = (.ok (decide ((i : Int) < s.ex.length)), { s with ch := c }) := rfl
    have b2 : idx (setW2 P n) .exL (.int i) { s with ch := c } = (match s.ex[i]? with | some t => .ok (.str t) | Option.none => .error (.exc "IndexError"), { s with ch := c }) := rfl
    have b3 (x : T) (s : S) : (setW2 P n).call "_[:_]" [.str x, (setW2 P n).int (t ++ [46]).length] s = (.ok (.str (x.take (t ++ [46]).length)), s) := rfl
    have b4 (x y : T) (s : S) : (setW2 P n).test "_ == _" [.str x, .str y] s = (.ok (decide (x = y)), s) := rfl
    have b5 (x : T) (s : S) : do_ (setW2 P n) "_.append(_)" [.nil, .str x] s = (.ok (), { s with ch := s.ch ++ [x] }) := rfl
    have b6 (s : S) : (setW2 P n).call "_ += _" [.int i, (setW2 P n).int 1] s = (.ok (.int ((i : Int) + 1)), s) := rfl
    refine (bind_ok b1).trans ?_
    by_cases hi : i < s.ex.length
    · rw [dif_pos hi, if_neg (by simp; omega)]
      have b2' : idx (setW2 P n) .exL (.int i) { s with ch := c } = (.ok (.str s.ex[i]), { s with ch := c }) := by rw [b2, List.getElem?_eq_getElem hi]
      refine (bind_ok b2').trans ((bind_ok (b3 _ _)).trans ((bind_ok (b4 _ _ _)).trans ?_))
      have e : decide (s.ex[i].take (t ++ [46]).length = t ++ [46]) = child t s.ex[i] := by unfold child; rw [List.length_append]; rfl
      rw [e]
      by_cases hc : child t s.ex[i] = true
      · rw [if_pos hc, if_pos hc]; exact (bind_ok b2').trans ((bind_ok (b5 _ _)).trans ((bind_ok (b6 _)).trans rfl))
      · rw [if_neg hc, if_neg hc]; exact (bind_ok (b6 _)).trans rfl
    · rw [dif_neg hi, if_pos (by simp; omega)]; rfl
  · rw [if_neg (by simpa using ht), if_neg ht]; rfl
/-- What a full configuration does for one named logger -/
def S.make (s : S) (t : T) : S :=
  let s := s.out t
  { s.get t with ls := upd (s.get t).ls t { P.common t ((s.get t).ls t) with off := false, prop := (P.logger t).prop.getD (P.common t ((s.get t).ls t)).prop } }
theorem make_run (t : T) (s : S) : do_ (setW2 P n) "_.configure_logger(_, _)" [.self, .str t, .lE t] s = (.ok (), { s.get t with ls := upd (s.get t).ls t { P.common t ((s.get t).ls t) with off := false, prop := (P.logger t).prop.getD (P.common t ((s.get t).ls t)).prop } }) := by
  have := confLogger_run P n t s Option.none (P.common t) (fun _ => rfl)
  show (do let _ ← (do confLogger (setW1 P n) (.self, .str t, .lE t, Option.none); return Z.none : M S Z Z) : M S Z Unit) s = _
  simp only [bind_run, this, pure_run]
/-- What is done for one of the names that are left -/
def S.rest (s : S) (t : T) : S :=
  if t ∈ s.ch then (if (s.ls t).ph then s else { s with ls := upd s.ls t { s.ls t with level := 0, hs := [], prop := true } }) else { s with ls := upd s.ls t { s.ls t with off := P.disable } }
theorem existing_run (s : S) (h : s.ex.length < n) : existingLoggers (setW1 P n) n (.exL, .nil, .bool P.disable) s = (.ok (), { s.ex.foldl (S.rest P) s with it := [] }) := by
  have r : now (setW1 P n) "logging.root" s = (.ok .root, s) := rfl
  have i1 : (setW1 P n).call "iter(_)" [.exL] s = (.ok .iter, { s with it := s.ex }) := rfl
  refine (bind_ok r).trans ((over_ok i1).trans ?_)
  refine names_run P (setW1 P n) (S.rest P) _ (fun _ => True) (fun _ => True) (fun _ => rfl) (fun s l => by funext t; unfold S.rest; dsimp only; split <;> (try split) <;> rfl) (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun s t _ _ => ?_) s.ex n s h (fun _ _ => trivial) trivial
  have a1 : (setW1 P n).attr "manager" .root s = (.ok .man, s) := rfl
  have a2 : (setW1 P n).attr "loggerDict" .man s = (.ok .tab, s) := rfl
  have a3 : idx (setW1 P n) .tab (.str t) s = (.ok (.log t), s) := rfl
  have a4 : isIn (setW1 P n) (.str t) .nil s = (.ok (decide (t ∈ s.ch)), s) := rfl
  have a5 : (setW1 P n).test "isinstance(_, logging.PlaceHolder)" [.log t] s = (.ok (s.ls t).ph, s) := rfl
  refine (bind_ok a1).trans ((bind_ok a2).trans ((bind_ok a3).trans ((bind_ok a4).trans ?_)))
  unfold S.rest
  by_cases hc : t ∈ s.ch
  · rw [if_pos (decide_eq_true hc), if_pos hc]
    refine (bind_ok a5).trans ?_
    cases hp : (s.ls t).ph with
    | true => rfl
    | false =>
      have b1 : do_ (setW1 P n) "_.setLevel(_)" [.log t, (setW1 P n).int 0] s = (.ok (), { s with ls := upd s.ls t { s.ls t with level := 0 } }) := rfl
      have b2 (s : S) : (setW1 P n).call "[]" [] s = (.ok .nil, s) := rfl
      have b3 (s : S) : (setW1 P n).setattr "handlers" (.log t) .nil s = (.ok (), { s with ls := upd s.ls t { s.ls t with hs := [] } }) := rfl
      have b4 (s : S) : (setW1 P n).setattr "propagate" (.log t) ((setW1 P n).bool true) s = (.ok (), { s with ls := upd s.ls t { s.ls t with prop := true } }) := rfl
      rw [if_pos rfl, if_neg (by simp)]
      refine (bind_ok b1).trans ((bind_ok (b2 _)).trans ((bind_ok (b3 _)).trans ((b4 _).trans ?_)))
      simp only [upd_same, upd_upd]
  · rw [if_neg (by simpa using hc), if_neg hc]; rfl
/-- The state after the full configuration -/
def S.done (s : S) : S := let s := P.loggers.foldl (S.make P) { s with ex := s.names.mergeSort leT }; { s.ex.foldl (S.rest P) s with it := [] }
theorem make_it (s : S) (l : List T) (t : T) : S.make P { s with it := l } t = { S.make P s t with it := l } := by
  unfold S.make S.get S.out; dsimp only
  by_cases a : t ∈ s.ex <;> by_cases b : t ∈ s.names <;> by_cases c : (s.ls t).ph = true <;> simp [a, b, c]
theorem rest_it (s : S) (l : List T) (t : T) : S.rest P { s with it := l } t = { S.rest P s t with it := l } := by
  unfold S.rest; dsimp only
  by_cases a : t ∈ s.ch <;> by_cases c : (s.ls t).ph = true <;> simp [a, c]
theorem fold_it (g : S → T → S) (hg : ∀ s l t, g { s with it := l } t = { g s t with it := l }) : ∀ (l : List T) (s : S) (i : List T), l.foldl g { s with it := i } = { l.foldl g s with it := i }
  | [], _, _ => rfl
  | t :: l, s, i => by rw [List.foldl_cons, hg, fold_it g hg l]; rfl
theorem make_ex (s : S) (t : T) : (S.make P s t).ex = (s.out t).ex ∧ (S.make P s t).ch = (s.out t).ch := (get_rest (s.out t) t).2.2
theorem full_run (s : S) (hP : P.handlers = []) (h1 : P.loggers.length < n) (h2 : s.names.length < n) : full (setW2 P n) n .self .conf .noD s = (.ok (), s.done P) := by
  have pos : 0 < n := by omega
  have p1 : (setW2 P n).call "_.pop(_, _)" [.conf, (setW2 P n).s "disable_existing_loggers", (setW2 P n).bool true] s = (.ok (.bool P.disable), s) := rfl
  have p2 : do_ (setW2 P n) "_clearExistingHandlers()" [] s = (.ok (), s) := rfl
  have e0 (b : Unit → Z → M S Z Unit) (s : S) : forX (setW2 P n) b .iter n () { s with it := [] } = (.ok (), { s with it := [] }) := by
    obtain ⟨m, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have nx : (setW2 P (m + 1)).next .iter { s with it := [] } = (.ok Option.none, { s with it := [] }) := rfl
    unfold forX whileX; refine (bind_ok (a := .inr ()) (s' := { s with it := [] }) ((bind_ok nx).trans rfl)).trans rfl
  have i0 (s : S) : (setW2 P n).call "iter(_)" [.noD] s = (.ok .iter, { s with it := [] }) := rfl
  have i1 (s : S) : (setW2 P n).call "iter(_)" [.nil] s = (.ok .iter, { s with it := [] }) := rfl
  have g1 (s : S) : (setW2 P n).call "_.get(_, _)" [.conf, (setW2 P n).s "formatters", .noD] s = (.ok .noD, s) := rfl
  have g2 (s : S) : (setW2 P n).call "_.get(_, _)" [.conf, (setW2 P n).s "filters", .noD] s = (.ok .noD, s) := rfl
  have g3 (s : S) : (setW2 P n).call "_.get(_, _)" [.conf, (setW2 P n).s "handlers", .noD] s = (.ok .hD, s) := rfl
  have g4 (s : S) : (setW2 P n).call "_.get(_, _)" [.conf, (setW2 P n).s "loggers", .noD] s = (.ok .lD, s) := rfl
  have m1 (s : S) : makeEach (setW2 P n) n .self .conf .noD "formatters" "_.configure_formatter(_)" "Unable to configure formatter %r" s = (.ok (), { s with it := [] }) := (bind_ok (g1 s)).trans ((over_ok (i0 s)).trans (e0 _ s))
  have m2 (s : S) : makeEach (setW2 P n) n .self .conf .noD "filters" "_.configure_filter(_)" "Unable to configure filter %r" s = (.ok (), { s with it := [] }) := (bind_ok (g2 s)).trans ((over_ok (i0 s)).trans (e0 _ s))
  have nl (s : S) : (setW2 P n).call "[]" [] s = (.ok .nil, s) := rfl
  have so (s : S) : (setW2 P n).call "sorted(_)" [.hD] s = (.ok .nil, s) := by show (if P.handlers = [] then (pure Z.nil : M S Z Z) else no) s = _; rw [if_pos hP]; rfl
  have m3 (s : S) : makeHandlers (setW2 P n) n .self .conf .noD s = (.ok (), { s with it := [] }) :=
    (bind_ok (g3 s)).trans ((bind_ok (nl s)).trans ((bind_ok (so s)).trans ((bind_ok ((over_ok (i1 s)).trans (e0 _ s))).trans ((over_ok (i1 _)).trans (e0 _ s)))))
  have ro (s : S) : now (setW2 P n) "logging.root" s = (.ok .root, s) := rfl
  have ln (s : S) : loggerNames (setW2 P n) .root s = (.ok .exL, { s with ex := s.names.mergeSort leT }) := rfl
  have i2 (s : S) : (setW2 P n).call "iter(_)" [.lD] s = (.ok .iter, { s with it := P.loggers }) := rfl
  have lE (t : T) (s : S) : idx (setW2 P n) .lD (.str t) s = (.ok (.lE t), s) := rfl
  let s1 : S := { s with ex := s.names.mergeSort leT }
  have L := names_run P (setW2 P n) (S.make P) (fun _ name => do
      takeOut (setW2 P n) n .exL .nil name
      orBad (setW2 P n) (do do_ (setW2 P n) "_.configure_logger(_, _)" [.self, name, ← idx (setW2 P n) .lD name]) "Unable to configure logger %r" name)
    (fun s => s.ex.length < n) (fun _ => True) (fun _ => rfl) (fun s l => by funext t; exact make_it P s l t)
    (fun s t h _ => by
      rw [(make_ex P s t).1]; unfold S.out; split
      · exact Nat.lt_of_le_of_lt (List.erase_sublist.length_le) h
      · exact h) (fun _ _ h => h) (fun s t h _ => (bind_ok (takeOut_run P n t s h)).trans (tryX_ok ((bind_ok (lE t _)).trans (make_run P n t _))))
    P.loggers n s1 h1 (fun _ _ => trivial) (by show (s.names.mergeSort leT).length < n; rw [List.length_mergeSort]; exact h2)
  have len : ∀ (l : List T) (s : S), s.ex.length < n → (l.foldl (S.make P) s).ex.length < n := by
    intro l; induction l with
    | nil => intro s h; exact h
    | cons t l ih =>
      intro s h; refine ih _ ?_
      rw [(make_ex P s t).1]; unfold S.out; split
      · exact Nat.lt_of_le_of_lt (List.erase_sublist.length_le) h
      · exact h
  have ex (s : S) (h : s.ex.length < n) : do_ (setW2 P n) "_handle_existing_loggers(_, _, _)" [.exL, .nil, .bool P.disable] s = (.ok (), { s.ex.foldl (S.rest P) s with it := [] }) := by
    show (do let _ ← (do existingLoggers (setW1 P n) n (.exL, .nil, .bool P.disable); return Z.none : M S Z Z) : M S Z Unit) s = _
    simp only [bind_run, existing_run P n s h, pure_run]
  unfold full
  refine (bind_ok p1).trans ((bind_ok p2).trans ((bind_ok (m1 _)).trans ((bind_ok (m2 _)).trans ((bind_ok (m3 _)).trans ((bind_ok (ro _)).trans ((bind_ok (ln _)).trans ((bind_ok (nl _)).trans ((bind_ok (g4 _)).trans
    ((bind_ok ((over_ok (i2 _)).trans L)).trans ((bind_ok (ex _ (len P.loggers s1 (by show (s.names.mergeSort leT).length < n; rw [List.length_mergeSort]; exact h2)))).trans ?_))))))))))
  exact (rootPart_run P n _ (fun _ => rfl) _).trans rfl

/-! ### What that state is -/

/-- What is true after the names `d` of the configuration, for the state `s0` before all -/
structure Inv (s0 : S) (d : List T) (s : S) : Prop where
  ex : ∀ x, x ∈ s.ex ↔ x ∈ s0.names ∧ x ∉ d
  nodup : s.ex.Nodup
  sorted : s.ex.Pairwise fun a b => leT a b = true
  ch : ∀ x ∈ s.ex, x ∈ s.ch ↔ ∃ p ∈ d, child p x = true
  on : ∀ x ∈ d, (s.ls x).off = false
  same : ∀ x, x ∉ d → s.ls x = s0.ls x
  names : ∀ x, x ∈ s.names ↔ x ∈ s0.names ∨ x ∈ d
theorem inv_step (s0 : S) (hc : ∀ p q, p ≠ [] → p ++ 46 :: q ∈ s0.names → p ∈ s0.names) (d : List T) (s : S) (t : T) (ht : t ≠ []) (I : Inv s0 d s) : Inv s0 (d ++ [t]) (S.make P s t) := by
  have on : ((S.make P s t).ls t).off = false := by unfold S.make; dsimp only; rw [upd_same]
  have oth (x : T) (h : x ≠ t) : (S.make P s t).ls x = s.ls x := by
    unfold S.make; dsimp only; rw [upd_other _ _ h, get_ls, if_neg h]; unfold S.out; split <;> rfl
  have nm (x : T) : x ∈ (S.make P s t).names ↔ x ∈ s.names ∨ x = t := by
    show x ∈ ((s.out t).get t).names ↔ _; rw [get_names]; unfold S.out; split <;> rfl
  have A : (∀ x ∈ d ++ [t], ((S.make P s t).ls x).off = false) ∧ (∀ x, x ∉ d ++ [t] → (S.make P s t).ls x = s0.ls x) ∧ ∀ x, x ∈ (S.make P s t).names ↔ x ∈ s0.names ∨ x ∈ d ++ [t] := by
    refine ⟨fun x h => ?_, fun x h => ?_, fun x => ?_⟩
    · by_cases e : x = t
      · subst e; exact on
      · rw [oth x e]; exact I.on x (by simpa [e] using h)
    · simp only [List.mem_append, List.mem_singleton, not_or] at h; rw [oth x h.2]; exact I.same x h.1
    · rw [nm, I.names]; simp [or_assoc]
  have mx := make_ex P s t
  by_cases h : t ∈ s.ex
  · obtain ⟨a, b, e, na, dr, er⟩ := split_at h
    have ex' : (S.make P s t).ex = a ++ b := by rw [mx.1]; unfold S.out; rw [if_pos h]; exact er
    have ch' : (S.make P s t).ch = s.ch ++ b.filter (child t) := by rw [mx.2]; unfold S.out; rw [if_pos h, dr]
    have nd := I.nodup; have so := I.sorted; rw [e] at nd so
    have nb : t ∉ b := by intro hb; rw [List.nodup_append] at nd; exact (List.nodup_cons.1 nd.2.1).1 hb
    have sub : (a ++ b).Sublist (a ++ t :: b) := List.Sublist.append (List.Sublist.refl a) (List.sublist_cons_self t b)
    refine ⟨fun x => ?_, ?_, ?_, fun x hx => ?_, A.1, A.2.1, A.2.2⟩
    · have := I.ex x; rw [e] at this
      rw [ex']; simp only [List.mem_append, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, or_false] at this ⊢
      constructor
      · intro hx
        have hn : x ≠ t := by rintro rfl; rcases hx with hx | hx; exact na hx; exact nb hx
        have := this.1 (by rcases hx with hx | hx; exact .inl hx; exact .inr (.inr hx)); exact ⟨this.1, this.2, hn⟩
      · rintro ⟨h1, h2, h3⟩; rcases this.2 ⟨h1, h2⟩ with hx | hx | hx
        · exact .inl hx
        · exact absurd hx h3
        · exact .inr hx
    · rw [ex']; exact nd.sublist sub
    · rw [ex']; exact so.sublist sub
    · rw [ex'] at hx
      have hx' : x ∈ s.ex := by rw [e]; exact sub.subset hx
      rw [ch', List.mem_append, I.ch x hx', List.mem_filter]
      constructor
      · rintro (⟨p, h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨p, by simp [h1], h2⟩
        · exact ⟨t, by simp, h2⟩
      · rintro ⟨p, h1, h2⟩
        simp only [List.mem_append, List.mem_singleton] at h1
        rcases h1 with h1 | rfl
        · exact .inl ⟨p, h1, h2⟩
        · refine .inr ⟨?_, h2⟩
          rcases List.mem_append.1 hx with ha | hb
          · obtain ⟨q, rfl⟩ := (child_iff p x).1 h2
            rw [List.pairwise_append] at so
            have := leT_antisymm _ _ (so.2.2 _ ha p (by simp)) (leT_prefix p _)
            rw [this] at ha; exact absurd ha na
          · exact hb
  · have ex' : (S.make P s t).ex = s.ex := by rw [mx.1]; unfold S.out; rw [if_neg h]
    have ch' : (S.make P s t).ch = s.ch := by rw [mx.2]; unfold S.out; rw [if_neg h]
    refine ⟨fun x => ?_, ex' ▸ I.nodup, ex' ▸ I.sorted, fun x hx => ?_, A.1, A.2.1, A.2.2⟩
    · rw [ex', I.ex]; simp only [List.mem_append, List.mem_singleton, not_or]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by rintro rfl; exact h ((I.ex x).2 ⟨h1, h2⟩)⟩
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    · rw [ex'] at hx; rw [ch', I.ch x hx]
      constructor
      · rintro ⟨p, h1, h2⟩; exact ⟨p, by simp [h1], h2⟩
      · rintro ⟨p, h1, h2⟩
        simp only [List.mem_append, List.mem_singleton] at h1
        rcases h1 with h1 | rfl
        · exact ⟨p, h1, h2⟩
        · obtain ⟨q, rfl⟩ := (child_iff p x).1 h2
          have := hc p q ht ((I.ex _).1 hx).1
          refine ⟨p, ?_, h2⟩
          by_cases hd : p ∈ d
          · exact hd
          · exact absurd ((I.ex p).2 ⟨this, hd⟩) h
theorem inv_fold (s0 : S) (hc : ∀ p q, p ≠ [] → p ++ 46 :: q ∈ s0.names → p ∈ s0.names) : ∀ (l d : List T) (s : S), (∀ t ∈ l, t ≠ []) → Inv s0 d s → Inv s0 (d ++ l) (l.foldl (S.make P) s)
  | [], d, s, _, I => by simpa using I
  | t :: l, d, s, h, I => by
    have := inv_fold s0 hc l (d ++ [t]) _ (fun x hx => h x (by simp [hx])) (inv_step P s0 hc d s t (h t (by simp)) I)
    simpa using this
theorem rest_fold : ∀ (l : List T) (s : S), l.Nodup → (l.foldl (S.rest P) s).names = s.names ∧ ∀ t, (l.foldl (S.rest P) s).ls t = if t ∈ l then (S.rest P s t).ls t else s.ls t
  | [], s, _ => ⟨rfl, fun t => by simp⟩
  | x :: l, s, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    obtain ⟨a, b⟩ := rest_fold l (S.rest P s x) h2
    have c : (S.rest P s x).names = s.names ∧ (S.rest P s x).ch = s.ch := by unfold S.rest; split <;> (try split) <;> exact ⟨rfl, rfl⟩
    have o (t : T) (h : t ≠ x) : (S.rest P s x).ls t = s.ls t := by unfold S.rest; split <;> (try split) <;> first | rfl | exact upd_other _ _ h
    refine ⟨a.trans c.1, fun t => ?_⟩
    rw [List.foldl_cons, b t]
    by_cases e : t = x
    · subst e; rw [if_neg h1, if_pos (by simp)]
    · have : (S.rest P (S.rest P s x) t).ls t = (S.rest P s t).ls t := by
        unfold S.rest at c o ⊢
        generalize hs : (if x ∈ s.ch then _ else _ : S) = s' at c o ⊢
        rw [c.2, o t e]
        split
        · split
          · exact o t e
          · simp only [upd_same]
        · simp only [upd_same]
      rw [this, o t e]; simp [e]
end
/-- For any loggers that exist, any names in `loggers` of the configuration with any entries, and any `disable_existing_loggers`: after the full configuration each named logger is enabled. A logger that is not named but is below a named one keeps `disabled` as it was; it gets the level 0, no handlers and `propagate` True (a placeholder stays as it was).
Every other one gets `disable_existing_loggers` as `disabled` and stays as it was in all else. There are no other new loggers.
Of the state: the names are different, and the name before each dot of a name is there too, as `getLogger` sees to; no name in the configuration is empty (that is the root logger). -/
def FullLaw : Prop := ∀ (P : Conf) (n : Nat) (s : S), P.handlers = [] → s.ch = [] → s.names.Nodup → (∀ p q, p ≠ [] → p ++ 46 :: q ∈ s.names → p ∈ s.names) → (∀ t ∈ P.loggers, t ≠ []) → P.loggers.length < n → s.names.length < n →
  ∃ s', full (setW2 P n) n .self .conf .noD s = (.ok (), s') ∧ (∀ t, t ∈ s'.names ↔ t ∈ s.names ∨ t ∈ P.loggers) ∧ (∀ t ∈ P.loggers, (s'.ls t).off = false) ∧
  ∀ t ∈ s.names, t ∉ P.loggers → ((∃ p ∈ P.loggers, ∃ q, t = p ++ 46 :: q) → s'.ls t = if (s.ls t).ph then s.ls t else { s.ls t with level := 0, hs := [], prop := true }) ∧
    ((¬∃ p ∈ P.loggers, ∃ q, t = p ++ 46 :: q) → s'.ls t = { s.ls t with off := P.disable })
theorem fullLaw_proven : FullLaw := fun P n s hP h0 hn hc ht h1 h2 => by
  have I0 : Inv s [] { s with ex := s.names.mergeSort leT } :=
    ⟨fun x => by simp [List.mem_mergeSort], (List.mergeSort_perm _ _).nodup_iff.2 hn, List.pairwise_mergeSort leT_trans leT_total _, fun x _ => by simp [h0], fun x h => by simp at h, fun _ _ => rfl, fun x => by simp⟩
  have I := inv_fold P s hc P.loggers [] _ ht I0
  rw [List.nil_append] at I
  generalize e : P.loggers.foldl (S.make P) { s with ex := s.names.mergeSort leT } = s1 at I
  obtain ⟨a, b⟩ := rest_fold P s1.ex s1 I.nodup
  have hd : s.done P = { s1.ex.foldl (S.rest P) s1 with it := [] } := by unfold S.done; rw [e]
  refine ⟨_, full_run P n s hP h1 h2, ?_, ?_, ?_⟩
  · intro t; rw [hd]; show t ∈ (s1.ex.foldl (S.rest P) s1).names ↔ _; rw [a, I.names]
  · intro t h; rw [hd]; show ((s1.ex.foldl (S.rest P) s1).ls t).off = false
    rw [b, if_neg (fun hx => ((I.ex t).1 hx).2 h)]; exact I.on t h
  · intro t h h'
    have hx := (I.ex t).2 ⟨h, h'⟩
    have hch : t ∈ s1.ch ↔ ∃ p ∈ P.loggers, ∃ q, t = p ++ 46 :: q := by rw [I.ch t hx]; simp only [child_iff]
    have hl : (s.done P).ls t = (S.rest P s1 t).ls t := by rw [hd]; show (s1.ex.foldl (S.rest P) s1).ls t = _; rw [b, if_pos hx]
    rw [hl, ← hch, ← I.same t h']
    unfold S.rest
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · rw [if_pos hc]; split
      · rfl
      · simp only [upd_same]
    · rw [if_neg hc]; simp only [upd_same]
/-- After a full configuration with `disable_existing_loggers` true, a logger is enabled exactly if it is named or below a named one, provided that none was disabled before. -/
def EnabledLaw : Prop := ∀ (P : Conf) (n : Nat) (s : S), P.disable = true → (∀ t, (s.ls t).off = false) → P.handlers = [] → s.ch = [] → s.names.Nodup → (∀ p q, p ≠ [] → p ++ 46 :: q ∈ s.names → p ∈ s.names) → (∀ t ∈ P.loggers, t ≠ []) →
  P.loggers.length < n → s.names.length < n → ∃ s', full (setW2 P n) n .self .conf .noD s = (.ok (), s') ∧ ∀ t ∈ s'.names, (s'.ls t).off = false ↔ t ∈ P.loggers ∨ ∃ p ∈ P.loggers, ∃ q, t = p ++ 46 :: q
theorem enabledLaw_proven : EnabledLaw := fun P n s hd ho hP h0 hn hc ht h1 h2 => by
  obtain ⟨s', e, a, b, c⟩ := fullLaw_proven P n s hP h0 hn hc ht h1 h2
  refine ⟨s', e, fun t h => ?_⟩
  by_cases h' : t ∈ P.loggers
  · simp [b t h', h']
  · have hs : t ∈ s.names := ((a t).1 h).resolve_right h'
    obtain ⟨c1, c2⟩ := c t hs h'
    by_cases k : ∃ p ∈ P.loggers, ∃ q, t = p ++ 46 :: q
    · rw [c1 k]; have := ho t; split <;> simp [this, k]
    · rw [c2 k]; simp [hd, h', k]
/-- The same without that condition, as the documentation says it -/
def EnabledAny : Prop := ∀ (P : Conf) (n : Nat) (s s' : S), P.disable = true → P.handlers = [] → s.ch = [] → s.names.Nodup → (∀ p q, p ≠ [] → p ++ 46 :: q ∈ s.names → p ∈ s.names) → (∀ t ∈ P.loggers, t ≠ []) →
  P.loggers.length < n → s.names.length < n → full (setW2 P n) n .self .conf .noD s = (.ok (), s') → ∀ t ∈ s'.names, (s'.ls t).off = false ↔ t ∈ P.loggers ∨ ∃ p ∈ P.loggers, ∃ q, t = p ++ 46 :: q
/-- The logger `a.b` was disabled by an earlier configuration; one that names `a` leaves it disabled. -/
theorem enabledAny_refuted : ¬EnabledAny := fun H => by
  let P : Conf := ⟨[], fun _ => {}, [[97]], fun _ => {}, false, true, fun _ l => l⟩
  let s : S := { names := [[97], [97, 46, 98]], ls := fun _ => { off := true } }
  have hc : ∀ p q, p ≠ [] → p ++ 46 :: q ∈ s.names → p ∈ s.names := by
    intro p q hp h
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h
    · cases p with
      | nil => exact absurd rfl hp
      | cons x p => simp at h
    · match p, hp, h with
      | [x], _, h => simp at h; simp [h.1]
      | [x, y], _, h => simp at h
      | x :: y :: z :: p, _, h => simp at h
  obtain ⟨s', e, a, b, c⟩ := fullLaw_proven P 5 s rfl rfl (by simp [s]) hc (by simp [P]) (by simp [P]) (by simp [s])
  have := (H P 5 s s' rfl rfl rfl (by simp [s]) hc (by simp [P]) (by simp [P]) (by simp [s]) e [97, 46, 98] ((a _).2 (by simp [s]))).2 (.inr ⟨[97], by simp [P], [98], rfl⟩)
  rw [(c [97, 46, 98] (by simp [s]) (by simp [P])).1 ⟨[97], by simp [P], [98], rfl⟩] at this
  exact absurd this (by simp [s])
end PyLean.TextLibs.Lf
