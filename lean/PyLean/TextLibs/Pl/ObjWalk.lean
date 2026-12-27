import PyLean.TextLibs.Pl.ObjRel

/-! `relative_to`, also with `walk_up`, in the outside of Pl/Obj.lean -/

namespace PyLean.TextLibs.Pl.Obj

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)
open PyLean.TextLibs.Pl.Text (cut joinT dots splitroot sepOf Parts parse show_ nameOf parentOf parentsOf)

/-- '..' -/
def dd : T := [46, 46]
/-- The loop of `relative_to` over the candidates, the other path and its parents: the first that is the path or one of its parents, with the number of those before it, or the text of ValueError -/
def walk (E : Env) (w up : Bool) (p q : Parts) : List Parts → Nat → Except T (Parts × Nat)
  | [], _ => .error (E.rep (show_ w p) ++ cs " and " ++ E.rep (show_ w q) ++ cs " have different anchors")
  | c :: l, n =>
    if under E w p c = true then .ok (c, n) else if up = false then .error (E.rep (show_ w p) ++ cs " is not in the subpath of " ++ E.rep (show_ w q))
    else if (nameOf c == dd) = true then .error (cs "'..' segment in " ++ E.rep (show_ w q) ++ cs " cannot be walked") else walk E w up p q l (n + 1)
/-- What `relative_to` computes: one '..' for each candidate before that one, and the names of the path after those of it -/
def relTo (E : Env) (w up : Bool) (p q : Parts) : Except T Parts := match walk E w up p q (q :: parentsOf q) 0 with
  | .ok (c, n) => .ok ([], [], List.replicate n dd ++ p.2.2.drop c.2.2.length)
  | .error t => .error t
/-- `m` raises `e` from the state `s1`, and what was there in `s` stays. -/
def Fe (E : Env) (s : PS) {α : Type} (m : PM α) (s1 : PS) (e : Ob) : Prop := ∃ s', m s1 = (.error e, s') ∧ Le E s s'

section
variable {E : Env} {W : World PS Ob} {α β : Type} {s s1 : PS} {w : Bool} {i : Nat} {raw : List T}

theorem Fe.val {m : PM α} {f : α → PM β} {v : α} {x : Ob} (h : Val E m s1 v) (l : Le E s s1) (k : ∀ s2, Le E s1 s2 → Le E s s2 → Fe E s (f v) s2 x) : Fe E s (m >>= f) s1 x := by
  obtain ⟨a, s2, e, l2, rfl⟩ := h; obtain ⟨s3, e', r⟩ := k s2 l2 (l.trans l2); exact ⟨s3, by rw [bind_run, e]; exact e', r⟩
theorem Fe.first {m : PM α} {f : α → PM β} {x : Ob} (h : Fe E s m s1 x) : Fe E s (m >>= f) s1 x := by
  obtain ⟨s2, e, l⟩ := h; exact ⟨s2, by rw [bind_run, e], l⟩
theorem Fe.step {m m' : PM α} {s2 : PS} {x : Ob} (e : m s1 = m' s2) (k : Fe E s m' s2 x) : Fe E s m s1 x := by
  obtain ⟨t, e', r⟩ := k; exact ⟨t, e.trans e', r⟩
theorem Fe.raise {x : Ob} (l : Le E s s1) : Fe E s (CoreLibs.Cli.raise x : PM α) s1 x := ⟨s1, rfl, l⟩
theorem Fr.bind {m : PM α} {f : α → PM β} {Q : α → PS → Prop} {R : β → PS → Prop} (h : Fr E s m s1 Q) (k : ∀ a s2, Le E s s2 → Q a s2 → Fr E s (f a) s2 R) : Fr E s (m >>= f) s1 R := by
  obtain ⟨a, s2, e, l, q⟩ := h; obtain ⟨b, s3, e', r⟩ := k a s2 l q; exact ⟨b, s3, by rw [bind_run, e]; exact e', r⟩
theorem Fr.er {m : PM α} {f : α → PM β} {Q : α → PS → Prop} {x : Ob} (h : Fr E s m s1 Q) (k : ∀ a s2, Le E s s2 → Q a s2 → Fe E s (f a) s2 x) : Fe E s (m >>= f) s1 x := by
  obtain ⟨a, s2, e, l, q⟩ := h; obtain ⟨s3, e', r⟩ := k a s2 l q; exact ⟨s3, by rw [bind_run, e]; exact e', r⟩
theorem To.fr {m : PM α} {Q : α → PS → Prop} (h : To E m s1 Q) (l : Le E s s1) : Fr E s m s1 Q := by
  obtain ⟨a, s2, e, l2, q⟩ := h; exact ⟨a, s2, e, l.trans l2, q⟩
theorem Er.fe {m : PM α} {x : Ob} (h : Er E m s1 x) (l : Le E s s1) : Fe E s m s1 x := by obtain ⟨s2, e, l2⟩ := h; exact ⟨s2, e, l.trans l2⟩

/-- The iterator `j` over `[a]` and the parents `jp` has given `m` items. -/
def ItAt (s : PS) (j : Nat) (a : Ob) (jp : Nat) : Nat → Prop
  | 0 => s.its[j]? = some ([a], .parents jp, 0)
  | m + 1 => s.its[j]? = some ([], .parents jp, m)
theorem le_set {j : Nat} {x : List Ob × Ob × Nat} (l : Le E s s1) (hj : s.its.length ≤ j) : Le E s { s1 with its := s1.its.set j x } :=
  ⟨l.paths, l.blank, l.pars, l.cells, fun k y h => by have := getElem_lt h; dsimp only; rw [List.getElem?_set_ne (by omega)]; exact l.its k y h⟩
/-- `next` gives the next candidate, or the end. -/
theorem next_run {j jp io m : Nat} {ro : List T} (D : Deep E 9 W) (hj : s.its.length ≤ j) (l : Le E s s1) (hp : IsPars s jp (.path w io) (pts w ro)) (ho : Is E s w io ro) (h : ItAt s1 j (.path w io) jp m) :
    Fr E s (W.next (.iter j)) s1 fun a s2 => ItAt s2 j (.path w io) jp (m + 1) ∧ match (pts w ro :: parentsOf (pts w ro))[m]? with
      | some c => ∃ v, a = some v ∧ IsP E s2 w v c
      | none => a = none := by
  obtain ⟨W, rfl, D⟩ := D
  have lj {x} (h : s1.its[j]? = some x) := getElem_lt h
  cases m with
  | zero =>
    have h : s1.its[j]? = some ([.path w io], .parents jp, 0) := h
    refine ⟨some (.path w io), { s1 with its := s1.its.set j ([], .parents jp, 0) }, ?_, le_set l hj, ?_, _, rfl, io, ro, rfl, (ho.le (le_set l hj)), rfl⟩
    · show nextS W (.iter j) s1 = _; unfold nextS; dsimp only; rw [bind_run (m := getS)]; dsimp only [getS]; rw [h]; rfl
    · show (s1.its.set j _)[j]? = _; rw [List.getElem?_set_self (lj h)]
  | succ m =>
    have h : s1.its[j]? = some ([], .parents jp, m) := h
    have I := parentsItem_run (E := E) D (pts_real w ro) (hp.le l) m
    have hI : ∀ e, on W "IndexError" (fun _ => (pure none : PM (Option Ob))) (.exc "IndexError" e) = some (pure none) := fun e => by obtain ⟨W', rfl⟩ := D.one; rfl
    have step1 : (step E W).next (.iter j) s1 = (do
        let r ← tryX (do let v ← parentsItem W (.parents jp, .int m); pure (some v)) (on W "IndexError" fun _ => pure none)
        let s ← getS
        putS { s with its := s.its.set j ([], .parents jp, m + 1) }
        pure r : PM (Option Ob)) s1 := by
      show nextS W (.iter j) s1 = _; unfold nextS; dsimp only; rw [bind_run (m := getS)]; dsimp only [getS]; rw [h]
    refine Fr.step step1 ?_
    have fin : ∀ (r : Option Ob) s2, Le E s1 s2 → (do let s ← getS; putS { s with its := s.its.set j ([], .parents jp, m + 1) }; pure r : PM (Option Ob)) s2 = (.ok r, { s2 with its := s2.its.set j ([], .parents jp, m + 1) }) := fun _ _ _ => rfl
    rw [List.getElem?_cons_succ]
    cases e : (parentsOf (pts w ro))[m]? with
    | none =>
      rw [e] at I
      obtain ⟨a, s2, e2, l2, rfl⟩ := Er.try_ (Q := fun a _ => a = none) (Er.first (f := fun v => (pure (some v) : PM (Option Ob))) I) (hI _) fun s1 _ => val_pure _
      refine ⟨none, { s2 with its := s2.its.set j ([], .parents jp, m + 1) }, by rw [bind_run, e2]; rfl, le_set (l.trans l2) hj, ?_, rfl⟩
      show (s2.its.set j _)[j]? = _; rw [List.getElem?_set_self (getElem_lt (l2.its _ _ h))]
    | some c =>
      rw [e] at I
      obtain ⟨a, s2, e2, l2, v, rfl, i', r', rfl, q, q'⟩ := To.try_ (g := on W "IndexError" fun _ => (pure none : PM (Option Ob))) (Q := fun a s1 => ∃ v, a = some v ∧ IsP E s1 w v c) (I.bind (f := fun v => (pure (some v) : PM (Option Ob))) fun a s1 l1 q => to_pure ⟨a, rfl, q⟩)
      refine ⟨_, { s2 with its := s2.its.set j ([], .parents jp, m + 1) }, by rw [bind_run, e2]; rfl, le_set (l.trans l2) hj, ?_, _, rfl, i', r', rfl, q, q'⟩
      show (s2.its.set j _)[j]? = _; rw [List.getElem?_set_self (getElem_lt (l2.its _ _ h))]
theorem replicate_dd (m : Nat) : ofT (List.replicate m dd) ++ [Ob.str dd] = ofT (List.replicate (m + 1) dd) := by
  rw [List.replicate_succ']; simp [ofT]
/-- The loop from the candidate `m` on -/
theorem walk_run {j jp io : Nat} {ro : List T} {up : Bool} (D : Deep E 9 W) (hj : s.its.length ≤ j) (hs : Is E s w i raw) (hp : IsPars s jp (.path w io) (pts w ro)) (ho : Is E s w io ro) :
    ∀ (rest : List Parts) (m n : Nat) (s1 : PS), (pts w ro :: parentsOf (pts w ro)).drop m = rest → rest.length < n → Le E s s1 → ItAt s1 j (.path w io) jp m →
      match walk E w up (pts w raw) (pts w ro) rest m with
      | .ok (c, k) => Fr E s (whileX W (commonStep W (.path w i) (.path w io) (.bool up) (.iter j)) n (ofT (List.replicate m dd))) s1 fun a s' => ∃ v, a = (v, ofT (List.replicate k dd)) ∧ IsP E s' w v c
      | .error t => Fe E s (whileX W (commonStep W (.path w i) (.path w io) (.bool up) (.iter j)) n (ofT (List.replicate m dd))) s1 (.exc "ValueError" [.str t])
  | _, m, 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | [], m, n + 1, s1, hr, hn, l, hi => by
    have N := next_run D hj l hp ho hi
    rw [List.getElem?_eq_none (by have := congrArg List.length hr; simp at this ⊢; omega)] at N
    unfold walk whileX commonStep; dsimp only; rw [bb]
    refine N.er fun a s2 l2 ⟨_, e⟩ => ?_
    subst e; dsimp only
    have R : ∀ t, W.repr (.str t) = pure (E.rep t) := fun t => by obtain ⟨W', rfl⟩ := D.one; rfl
    rw [bb]; refine Fe.val (c_str (D.to (by decide)) (hs.le l2)) l2 fun s3 _ l3 => ?_
    rw [R, bb, pb, bb]; refine Fe.val (c_str (D.to (by decide)) (ho.le l3)) l3 fun s4 _ l4 => ?_
    rw [R, bb, pb]
    have F : ∀ t, (fail W "ValueError" t : PM (List Ob ⊕ Ob × List Ob)) = raise (.exc "ValueError" [.str t]) := fun t => by obtain ⟨W', rfl⟩ := D.one; rfl
    rw [F]; exact Fe.first (Fe.raise l4)
  | c :: rest, m, n + 1, s1, hr, hn, l, hi => by
    have hm : (pts w ro :: parentsOf (pts w ro))[m]? = some c := by
      have := congrArg (·[0]?) hr; simpa using this
    have hr' : (pts w ro :: parentsOf (pts w ro)).drop (m + 1) = rest := by rw [← List.drop_drop, hr]; rfl
    have N := next_run D hj l hp ho hi
    rw [hm] at N
    have R : ∀ t, W.repr (.str t) = pure (E.rep t) := fun t => by obtain ⟨W', rfl⟩ := D.one; rfl
    have F : ∀ t, (fail W "ValueError" t : PM (List Ob ⊕ Ob × List Ob)) = raise (.exc "ValueError" [.str t]) := fun t => by obtain ⟨W', rfl⟩ := D.one; rfl
    have B : ∀ b, W.truth (.bool b) = pure b := fun t => by obtain ⟨W', rfl⟩ := D.one; rfl
    have S : W.s ".." = .str dd := by obtain ⟨W', rfl⟩ := D.one; rfl
    have Q : ∀ a b, W.test "_ == _" [.str a, .str b] = pure (a == b) := fun a b => by obtain ⟨W', rfl⟩ := D.one; rfl
    have IH := fun s1 => walk_run (up := up) D hj hs hp ho rest (m + 1) n s1 hr' (by simp at hn; omega)
    unfold walk
    -- what the pass does before it looks at `found`
    have key : ∀ (v : Ob) (s2 : PS), Le E s s2 → IsP E s2 w v c → ∃ s3, Le E s2 s3 ∧ Le E s s3 ∧ ∀ (k : Bool → PM (List Ob ⊕ Ob × List Ob)) (G : List Ob ⊕ Ob × List Ob → PM (Ob × List Ob)),
        (W.test "_ == _" [v, .path w i] >>= fun a => (if a = true then pure true >>= k else W.attr "parents" (.path w i) >>= fun x => W.test "_ in _" [v, x] >>= k) >>= G) s2 = (k (under E w (pts w raw) c) >>= G) s3 := by
      rintro v s2 l2 ⟨iv, rv, rfl, hv, hq⟩
      have h2 := hs.le l2
      obtain ⟨b, s3, e3, l3, rfl⟩ := t_eq (E := E) (D.to (by decide : 5 ≤ 9)) hv h2
      rw [hq] at e3
      unfold under
      cases b : eqP E w c w (pts w raw) with
      | true => exact ⟨s3, l3, l2.trans l3, fun k G => by rw [bind_run, e3, b]; rfl⟩
      | false =>
        obtain ⟨a, s4, e4, l4, jq, rfl, hj⟩ := a_parents (E := E) (D.to (by decide : 5 ≤ 9)) (h2.le l3)
        obtain ⟨b, s5, e5, l5, rfl⟩ := t_in (E := E) (rx := rv) D (pts_real w raw) hj ((hv.le l3).le l4)
        rw [hq] at e5
        refine ⟨s5, (l3.trans l4).trans l5, ((l2.trans l3).trans l4).trans l5, fun k G => ?_⟩
        rw [bind_run, e3, b]; dsimp only; rw [ite_eq_right (by decide), bb, bind_run, e4]; dsimp only; rw [bb, bind_run, e5]; rfl
    by_cases u : under E w (pts w raw) c = true
    · rw [ite_eq_left u]; dsimp only
      unfold whileX commonStep; rw [bb]
      refine N.bind fun a s2 l2 ⟨hi2, v, e, hv⟩ => ?_
      subst e; dsimp only; rw [bb]
      obtain ⟨s3, l3, l3', e3⟩ := key v s2 l2 hv
      refine Fr.step (e3 _ _) ?_
      rw [u, ite_eq_left rfl, pb]
      exact Fr.done l3' ⟨v, rfl, by obtain ⟨i', r', a, b, d⟩ := hv; exact ⟨i', r', a, b.le l3, d⟩⟩
    · rw [ite_eq_right u]
      cases up with
      | false =>
        rw [ite_eq_left rfl]; dsimp only
        unfold whileX commonStep; rw [bb]
        refine N.er fun a s2 l2 ⟨hi2, v, e, hv⟩ => ?_
        subst e; dsimp only; rw [bb]
        obtain ⟨s3, l3, l3', e3⟩ := key v s2 l2 hv
        refine Fe.step (e3 _ _) ?_
        rw [Bool.eq_false_iff.2 u, ite_eq_right (by decide), bb, B, pb, ite_eq_left rfl, bb]
        refine Fe.val (c_str (D.to (by decide)) (hs.le l3')) l3' fun s4 _ l4 => ?_
        rw [R, bb, pb, bb]; refine Fe.val (c_str (D.to (by decide)) (ho.le l4)) l4 fun s5 _ l5 => ?_
        rw [R, bb, pb, F]; exact Fe.first (Fe.raise l5)
      | true =>
        rw [ite_eq_right (by decide)]
        have nm : ∀ s2 v, Le E s s2 → IsP E s2 w v c → Val E (W.attr "name" v) s2 (.str (nameOf c)) := by
          rintro s2 v l2 ⟨i', r', rfl, h, rfl⟩; exact a_name (D.to (by decide)) h
        by_cases d : (nameOf c == dd) = true
        · rw [ite_eq_left d]; dsimp only
          unfold whileX commonStep; rw [bb]
          refine N.er fun a s2 l2 ⟨hi2, v, e, hv⟩ => ?_
          subst e; dsimp only; rw [bb]
          obtain ⟨s3, l3, l3', e3⟩ := key v s2 l2 hv
          have hv3 : IsP E s3 w v c := by obtain ⟨i', r', a, b, d⟩ := hv; exact ⟨i', r', a, b.le l3, d⟩
          refine Fe.step (e3 _ _) ?_
          rw [Bool.eq_false_iff.2 u, ite_eq_right (by decide), bb, B, pb, ite_eq_right (by decide), bb]
          refine Fe.val (nm s3 v l3' hv3) l3' fun s4 _ l4 => ?_
          rw [bb, S, Q, d, pb, ite_eq_left rfl, bb]
          refine Fe.val (c_str (D.to (by decide)) (ho.le l4)) l4 fun s5 _ l5 => ?_
          rw [R, bb, pb, F]; exact Fe.first (Fe.raise l5)
        · rw [ite_eq_right d]
          -- the pass ends with one '..' more
          have go : ∃ s3, Le E s s3 ∧ ItAt s3 j (.path w io) jp (m + 1) ∧ whileX W (commonStep W (.path w i) (.path w io) (.bool true) (.iter j)) (n + 1) (ofT (List.replicate m dd)) s1 =
              whileX W (commonStep W (.path w i) (.path w io) (.bool true) (.iter j)) n (ofT (List.replicate (m + 1) dd)) s3 := by
            obtain ⟨a, s2, e2, l2, hi2, v, rfl, hv⟩ := N
            obtain ⟨s3, l3, l3', e3⟩ := key v s2 l2 hv
            have hv3 : IsP E s3 w v c := by obtain ⟨i', r', a, b, d⟩ := hv; exact ⟨i', r', a, b.le l3, d⟩
            obtain ⟨b, s4, e4, l4, rfl⟩ := nm s3 v l3' hv3
            refine ⟨s4, l3'.trans l4, ?_, ?_⟩
            · exact l4.its _ _ (l3.its _ _ hi2)
            · have H : ∀ G : List Ob ⊕ Ob × List Ob → PM (Ob × List Ob), (commonStep W (.path w i) (.path w io) (.bool true) (.iter j) (ofT (List.replicate m dd)) >>= G) s1 = G (.inl (ofT (List.replicate (m + 1) dd))) s4 := fun G => by
                unfold commonStep
                rw [bb, bind_run, e2]; dsimp only; rw [bb]
                refine (e3 _ G).trans ?_
                rw [Bool.eq_false_iff.2 u, ite_eq_right (by decide), bb, B, pb, ite_eq_right (by decide), bb, bind_run, e4]; dsimp only
                rw [bb, S, Q, Bool.eq_false_iff.2 d, pb, ite_eq_right (by decide), pb, replicate_dd]
              exact H _
          obtain ⟨s3, l3, hi3, e3⟩ := go
          have IH := IH s3 l3 hi3
          cases k : walk E w true (pts w raw) (pts w ro) rest (m + 1) with
          | ok ck => rw [k] at IH; exact Fr.step e3 IH
          | error t => rw [k] at IH; obtain ⟨s4, e4, l4⟩ := IH; exact ⟨s4, e3.trans e4, l4⟩
/-- Names of a path after '..'s are the names of a path. -/
theorem real_rel {p : Parts} (h : Text.Real w p) (n k : Nat) : parse w (show_ w ([], [], List.replicate n dd ++ p.2.2.drop k)) = ([], [], List.replicate n dd ++ p.2.2.drop k) := by
  cases w
  · obtain ⟨t, rfl⟩ := h; have h := Text.parse_px t
    refine Text.parse_show ⟨rfl, .inl rfl, fun a m => ?_⟩
    rcases List.mem_append.1 m with m | m
    · rw [(List.mem_replicate.1 m).2]; decide
    · exact h.2.2 a (List.mem_of_mem_drop m)
  · have n' := Text.real_names h
    have e : parse true [97] = ([], [], [[97]]) := by decide +kernel
    have := Text.win_good [97] (List.replicate n dd ++ p.2.2.drop k) (fun a m => ?_) (by rw [e]; intro c; cases c)
    · rw [e] at this; exact this
    · rcases List.mem_append.1 m with m | m
      · rw [(List.mem_replicate.1 m).2]; decide
      · exact n' a (List.mem_of_mem_drop m)
/-- `relative_to` computes `relTo`: a new path, or ValueError with that text. -/
theorem relativeTo_run {o : Ob} {r : List T} {up : Option Bool} {n : Nat} (D : Deep E 9 W) (h : Is E s w i raw) (ho : Oth E s w o r) (hn : (pts w r).2.2.length + 1 < n) :
    match relTo E w (up.getD false) (pts w raw) (pts w r) with
    | .ok q => Gives E (relativeTo W n (.path w i, o, up.map .bool)) s w q
    | .error t => Er E (relativeTo W n (.path w i, o, up.map .bool)) s (.exc "ValueError" [.str t]) := by
  unfold relativeTo relTo
  obtain ⟨a, s1, e1, l1, io, rfl, ho1⟩ := asPath_run (i := i) (D.to (by decide : 6 ≤ 9)) ho
  obtain ⟨b, s2, e2, l2, jp, rfl, hp⟩ := a_parents (E := E) (D.to (by decide : 5 ≤ 9)) ho1
  have l12 := l1.trans l2
  have ho2 := ho1.le l2
  have h2 := h.le l12
  let s3 : PS := { s2 with its := s2.its ++ [([.path w io], .parents jp, 0)] }
  have l3 : Le E s2 s3 := ⟨fun _ _ _ h => h, fun _ _ h => h, .refl _, .refl _, .app _ _⟩
  have ec : W.call "chain(_, _)" [W.lst [.path w io], .parents jp] s2 = (.ok (.iter s2.its.length), s3) := by obtain ⟨W', rfl⟩ := D.one; rfl
  have b0 : W.bool false = .bool false := by obtain ⟨W', rfl⟩ := D.one; rfl
  have eu : (up.map Ob.bool).getD (W.bool false) = .bool (up.getD false) := by rw [b0]; cases up <;> rfl
  dsimp only
  rw [eu]
  have hi : ItAt s3 s2.its.length (.path w io) jp 0 := by show (s2.its ++ _)[s2.its.length]? = _; simp
  have L := walk_run (up := up.getD false) D (Nat.le_refl _) h2 hp ho2 (pts w r :: parentsOf (pts w r)) 0 n s3 rfl (by simpa [parentsOf] using hn) l3 hi
  have z : ofT (List.replicate 0 dd) = [] := rfl
  rw [z] at L
  cases k : walk E w (up.getD false) (pts w raw) (pts w r) (pts w r :: parentsOf (pts w r)) 0 with
  | error t =>
    rw [k] at L; dsimp only
    obtain ⟨s4, e4, l4⟩ := L
    refine ⟨s4, ?_, l12.trans l4⟩
    rw [bind_run, e1]; dsimp only; rw [bind_run, e2]; dsimp only; rw [bind_run, ec]; dsimp only
    rw [bind_run, e4]
  | ok ck =>
    obtain ⟨c, k'⟩ := ck
    rw [k] at L; dsimp only
    obtain ⟨a, s4, e4, l4, v, rfl, iv, rv, rfl, hv, hq⟩ := L
    have rest : Gives E (do
        let t ← W.attr "_tail" (.path w i)
        let m ← W.num "len(_)" [← W.attr "_tail" (.path w iv)]
        let l ← W.items (← W.call "_[_:]" [t, W.int m])
        W.call "_._from_parsed_parts(_, _, _)" [.path w i, W.s "", W.s "", W.lst (ofT (List.replicate k' dd) ++ l)]) s4 w ([], [], List.replicate k' dd ++ (pts w raw).2.2.drop c.2.2.length) := by
      refine vb (a_tail (D.to (by decide)) (h2.le l4)) fun s5 l5 => ?_
      refine vb (a_tail (D.to (by decide)) (hv.le l5)) fun s6 l6 => ?_
      have C := c_fromParts (s := s6) (i := i) (w := w) (D.to (by decide : 8 ≤ 9)) (real_rel (pts_real w raw) k' c.2.2.length) (.inl rfl)
      obtain ⟨W', rfl⟩ := D.one
      prim []; rw [hq, from_nat]
      have : ofT (List.replicate k' dd) ++ (ofT (pts w raw).2.2).drop c.2.2.length = ofT (List.replicate k' dd ++ (pts w raw).2.2.drop c.2.2.length) := by unfold ofT; rw [List.map_append, List.map_drop]
      rw [this]; exact C
    obtain ⟨a, s5, e5, l5, q⟩ := rest
    refine ⟨a, s5, ?_, (l12.trans l4).trans l5, q⟩
    rw [bind_run, e1]; dsimp only; rw [bind_run, e2]; dsimp only; rw [bind_run, ec]; dsimp only
    rw [bind_run, e4]
    exact e5
end
end PyLean.TextLibs.Pl.Obj
