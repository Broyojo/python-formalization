import PyLean.TextLibs.Pl.ObjPosix

/-! The laws of Pl/TextFinal.lean, and more, for the bodies of Pl/Pure.lean, which run in the outside of Pl/Obj.lean -/

namespace PyLean.TextLibs.Pl.Obj

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)
open PyLean.TextLibs.Pl.Text (cut joinT dots splitroot sepOf Parts parse show_ nameOf parentOf parentsOf stemOf suffixOf)

/-- A method with no argument, and one with one -/
abbrev B1 := World PS Ob → Ob → PM Ob
abbrev B2 := World PS Ob → Ob × Ob → PM Ob
/-- Both end without an exception and give the same value. -/
def Same (E : Env) (s : PS) (a b : PM Ob) : Prop := ∃ v, Val E a s v ∧ Val E b s v
/-- `m` raises ValueError. -/
def Refuses (E : Env) (s : PS) (m : PM Ob) : Prop := ∃ t, Er E m s (.exc "ValueError" [.str t])
/-- `m` gives something. -/
def Works (s : PS) (m : PM Ob) : Prop := ∃ a s', m s = (.ok a, s')
/-- `type(p)(t)` -/
def again (W : World PS Ob) (w : Bool) (t : Ob) : PM Ob := W.callKw (.cls w) [t] []

section
variable {E : Env} {W : World PS Ob} {α β : Type} {s s1 : PS} {w : Bool} {i : Nat} {raw : List T}
theorem deep {n k : Nat} (h : 12 ≤ n) (hk : k ≤ 12 := by decide) : Deep E k (world E n) := (world_deep E n).to (Nat.le_trans hk h)
theorem gb {m : PM Ob} {f : Ob → PM β} {q : Parts} {R : β → PS → Prop} (h : Gives E m s w q) (k : ∀ i raw s', Le E s s' → Is E s' w i raw → pts w raw = q → To E (f (.path w i)) s' R) : To E (m >>= f) s R :=
  h.bind fun a s' l ⟨i, raw, e, hi, hq⟩ => by subst e; exact k i raw s' l hi hq
theorem nb {m : PM Ob} {f : Ob → PM β} {r : List T} {R : β → PS → Prop} (h : New E m s w r) (k : ∀ i s', Le E s s' → Is E s' w i r → To E (f (.path w i)) s' R) : To E (m >>= f) s R :=
  h.bind fun a s' l ⟨i, e, hi⟩ => by subst e; exact k i s' l hi
theorem New.gives {m : PM Ob} {r : List T} (h : New E m s w r) : Gives E m s w (pts w r) := by
  obtain ⟨a, s1, e, l, i, rfl, hi⟩ := h; exact ⟨_, s1, e, l, i, r, rfl, hi, rfl⟩
theorem again_run (D : Deep E 5 W) (t : T) : New E (again W w (.str t)) s w [t] := c_make D (.str t .nil)
theorem Val.uniq {m : PM α} {v v' : α} (h : Val E m s v) (h' : Val E m s v') : v = v' := by
  obtain ⟨a, s1, e, _, rfl⟩ := h; obtain ⟨b, s2, e', _, rfl⟩ := h'; rw [e] at e'; cases e'; rfl
theorem Same.iff {a b : PM Ob} {u v : Ob} (h : Val E a s u) (h' : Val E b s v) : Same E s a b ↔ u = v :=
  ⟨fun ⟨x, h1, h2⟩ => (h.uniq h1).trans (h2.uniq h'), fun e => ⟨u, h, e ▸ h'⟩⟩
theorem Er.works {m : PM Ob} {e : Ob} (h : Er E m s e) : ¬Works s m := fun ⟨_, _, k⟩ => by obtain ⟨_, h, _⟩ := h; rw [h] at k; cases k
theorem To.works {m : PM Ob} {Q : Ob → PS → Prop} (h : To E m s Q) : Works s m := by obtain ⟨a, s1, e, _⟩ := h; exact ⟨a, s1, e⟩
theorem Out.works {m : PM Ob} {o : Option Parts} {t : T} (h : Out E m s w o t) (k : Works s m) : ∃ q, o = some q ∧ Gives E m s w q := by
  cases o with
  | some q => exact ⟨q, rfl, h⟩
  | none => exact absurd k (Er.works h)
theorem Out.iff {m : PM Ob} {o : Option Parts} {t : T} (h : Out E m s w o t) : Works s m ↔ ∃ q, o = some q :=
  ⟨fun k => let ⟨q, e, _⟩ := h.works k; ⟨q, e⟩, fun ⟨q, e⟩ => by subst e; exact To.works h⟩
/-- The properties `drive`, `root` and `_tail`, run -/
def driveB : B1 := fun W => parsed W "_drv"
def rootB : B1 := fun W => parsed W "_root"
def tailB : B1 := fun W => parsed W "_tail_cached"
theorem drive_run (D : Deep E 1 W) (h : Is E s w i raw) : Val E (driveB W (.path w i)) s (.str (pts w raw).1) := a_drive (W := step E W) ⟨W, rfl, D⟩ h
theorem root_run (D : Deep E 1 W) (h : Is E s w i raw) : Val E (rootB W (.path w i)) s (.str (pts w raw).2.1) := a_root (W := step E W) ⟨W, rfl, D⟩ h
theorem tail_run (D : Deep E 1 W) (h : Is E s w i raw) : Val E (tailB W (.path w i)) s (.lst (ofT (pts w raw).2.2)) := a_tail (W := step E W) ⟨W, rfl, D⟩ h
theorem pts_one (w : Bool) (t : T) : pts w [t] = parse w t := rfl
end

/-! ### Each path is what its own text says -/

/-- `m` gives a path for which each function of `fs` has the value that it has for the path made of the text. -/
def Settled (E : Env) (s : PS) (W : World PS Ob) (w : Bool) (str : B1) (fs : List B1) (m : PM Ob) : Prop :=
  ∀ f ∈ fs, Same E s (do f W (← m)) (do let q ← m; f W (← again W w (← str W q)))
def LawRoundB (str drive root tail par : B1) (wn ws wx : B2) (rel : World PS Ob → Nat → Ob × Ob × Option Ob → PM Ob) : Prop :=
  ∀ (E : Env) (n : Nat) (s : PS) (w : Bool) (i : Nat) (raw : List T), 12 ≤ n → Is E s w i raw →
    let W := world E n; let S := Settled E s W w str [str, drive, root, tail]
    S (pure (.path w i)) ∧ S (par W (.path w i)) ∧ (∀ t, Works s (wn W (.path w i, .str t)) → S (wn W (.path w i, .str t))) ∧ (∀ t, Works s (ws W (.path w i, .str t)) → S (ws W (.path w i, .str t))) ∧
    (∀ t, Works s (wx W (.path w i, .str t)) → S (wx W (.path w i, .str t))) ∧
    ∀ j raw' up k, Is E s w j raw' → (pts w raw').2.2.length + 1 < k → Works s (rel W k (.path w i, .path w j, some (.bool up))) → S (rel W k (.path w i, .path w j, some (.bool up)))
theorem settled {E : Env} {n : Nat} {s : PS} {w : Bool} {m : PM Ob} {q : Parts} (hn : 12 ≤ n) (h : Gives E m s w q) : Settled E s (world E n) w pureStr [pureStr, driveB, rootB, tailB] m := by
  have key : ∀ (f : B1) (g : Parts → Ob), (∀ s i raw, Is E s w i raw → Val E (f (world E n) (.path w i)) s (g (pts w raw))) → Same E s (do f (world E n) (← m)) (do let q ← m; f (world E n) (← again (world E n) w (← pureStr (world E n) q))) := by
    intro f g H
    refine ⟨g q, gb h fun i raw s1 l hi hq => hq ▸ H _ _ _ hi, gb h fun i raw s1 l hi hq => vb (pureStr_run (deep hn) hi) fun s2 l2 => nb (again_run (deep hn) _) fun j s3 l3 hj => ?_⟩
    have := H _ _ _ hj; rw [pts_one, Text.real_round (pts_real w raw), hq] at this; exact this
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact key _ (fun p => .str (show_ w p)) fun _ _ _ h => pureStr_run (deep hn) h
  · exact key _ (fun p => .str p.1) fun _ _ _ h => drive_run (deep hn) h
  · exact key _ (fun p => .str p.2.1) fun _ _ _ h => root_run (deep hn) h
  · exact key _ (fun p => .lst (ofT p.2.2)) fun _ _ _ h => tail_run (deep hn) h
theorem lawRoundB_proven : LawRoundB pureStr driveB rootB tailB parent withName withStem withSuffix relativeTo := by
  intro E n s w i raw hn h
  have O : ∀ {m : PM Ob} {o t}, Out E m s w o t → Works s m → Settled E s (world E n) w pureStr [pureStr, driveB, rootB, tailB] m := fun h k => let ⟨_, _, g⟩ := h.works k; settled hn g
  refine ⟨settled hn (to_pure ⟨i, raw, rfl, h, rfl⟩), settled hn (parent_run (deep hn) h), fun t => ?_, fun t => O (withStem_run (deep hn) h t), fun t => O (withSuffix_run (deep hn) h t), fun j raw' up k h' hk hw => ?_⟩
  · have := withName_run (E := E) (deep hn) h t
    refine O (o := Text.withName w (pts w raw) t) (t := nameText E w (pts w raw) t) ?_
    unfold Out; split at this <;> simp_all
  · have := relativeTo_run (up := some up) (deep hn) h (.inr ⟨j, rfl, h'⟩) hk
    split at this
    · exact settled hn this
    · exact absurd hw (Er.works this)

/-! ### Joining, the parent and the name, on POSIX -/

/-- The parts of `p / q`: those of `q`, if it has a root, else the root of `p` and the names of both -/
def both (p q : Parts) : Parts := if q.2.1 = [] then (p.1, p.2.1, p.2.2 ++ q.2.2) else q
theorem parse_abs {t : T} (h : t.head? = some 47) : (parse false t).2.1 ≠ [] := by
  cases t with
  | nil => cases h
  | cons c a =>
    obtain rfl : c = 47 := by simpa using h
    rcases Text.root_rest (47 :: a) with ⟨r, y, e, hr, hy⟩ | ⟨z, e⟩
    · rw [e, Text.parse_root hr hy (by rw [← e]; simp)]
      rcases hr with rfl | rfl | rfl
      · exact absurd rfl (hy 47 a e.symm)
      · simp
      · simp
    · rw [e, Text.parse_root3]; simp
theorem both_over (p x : Parts) (t : T) : both p (Text.over x t) = Text.over (both p x) t := by
  unfold Text.over; by_cases h : t.head? = some 47
  · rw [ite_eq_left h, ite_eq_left h]; unfold both; rw [ite_eq_right (parse_abs h)]
  · rw [ite_eq_right h, ite_eq_right h]; unfold both; split
    · simp
    · rfl
theorem pts_snoc (raw : List T) (t : T) : pts false (raw ++ [t]) = Text.over (pts false raw) t := by
  unfold pts; rw [← Text.parse_join]; congr 1
  match raw with
  | [] => simp only [List.nil_append, rawText]; unfold Text.joinTwo; split <;> rfl
  | [a] => simp only [List.cons_append, List.nil_append, rawText, joinPy_px]; rfl
  | a :: b :: l => simp only [List.cons_append, rawText, joinPy_px]; rw [← List.cons_append, List.foldl_append]; rfl
/-- What a path has when others are joined to it -/
theorem pts_append (raw r : List T) : pts false (raw ++ r) = both (pts false raw) (pts false r) := by
  suffices ∀ l : List T, pts false (raw ++ l.reverse) = both (pts false raw) (pts false l.reverse) by simpa using this r.reverse
  intro l; induction l with
  | nil => have : pts false [] = ([], [], []) := rfl
           rw [List.reverse_nil, List.append_nil, this]; unfold both; simp
  | cons t l ih => rw [List.reverse_cons, ← List.append_assoc, pts_snoc, pts_snoc, ih, both_over]
section
variable {E : Env} {W : World PS Ob} {s : PS} {i j : Nat} {raw raw' : List T}
theorem px_pts (raw : List T) : Text.Px (pts false raw) := Text.parse_px _
theorem pureEq_px (D : Deep E 4 W) (h : Is E s false i raw) (h' : Is E s false j raw') : Val E (pureEq W (.path false i, .path false j)) s (.bool (decide (pts false raw = pts false raw'))) := by
  refine (pureEq_run D h h').of ?_
  congr 1; rw [Bool.eq_iff_iff]; simp only [norm, Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.and_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨Text.show_inj (px_pts _) (px_pts _), fun h => by rw [h]⟩
end
/-- `p.parent / p.name == p`, for each path with a name, on POSIX -/
def LawParentB (par name : B1) (div eq : B2) : Prop := ∀ (E : Env) (n : Nat) (s : PS) (i : Nat) (raw : List T) (nm : T), 12 ≤ n → Is E s false i raw →
  let W := world E n; let p := Ob.path false i
  Val E (name W p) s (.str nm) → nm ≠ [] → 47 ∉ nm ∧ Val E (do let a ← par W p; let b ← name W p; eq W (← div W (a, b), p)) s (.bool true)
theorem lawParentB_proven : LawParentB parent name truediv pureEq := by
  intro E n s i raw nm hn h W p hv hne
  have e : nm = nameOf (pts false raw) := by have := hv.uniq (name_run (deep hn) h); cases this; rfl
  subst e
  have ne : (pts false raw).2.2 ≠ [] := fun e => hne (by unfold nameOf; rw [e]; rfl)
  have ⟨ns, _⟩ := Text.lawParent_proven _ (pts_real false raw) ne
  refine ⟨ns, ?_⟩
  refine gb (parent_run (deep hn) h) fun ip rp s1 l1 hp hq => vb (name_run (deep hn) (h.le l1)) fun s2 l2' => nb (truediv_run (deep hn) (hp.le l2') (.str _ .nil)) fun iq s3 l3 hr => ?_
  refine (pureEq_px (deep hn) hr (((h.le l1).le l2').le l3)).of ?_
  congr 1; rw [decide_eq_true_eq, pts_append, hq, pts_one]
  have nn : Text.Name 47 (nameOf (pts false raw)) := by
    unfold nameOf; rw [List.getLast?_eq_some_getLast ne]; exact (px_pts raw).2.2 _ (List.getLast_mem ne)
  have hd : ¬(nameOf (pts false raw)).head? = some 47 := fun h => ns (List.mem_of_mem_head? h)
  have := Text.parse_join [] (nameOf (pts false raw))
  have j0 : Text.joinTwo [] (nameOf (pts false raw)) = nameOf (pts false raw) := by unfold Text.joinTwo; rw [ite_eq_right hd]; rfl
  rw [j0] at this; unfold Text.over at this; rw [ite_eq_right hd, Text.names_one nn] at this
  have p0 : parse false [] = ([], [], []) := rfl
  rw [this, p0]; unfold both; simp only [List.nil_append, ite_true]
  unfold nameOf parentOf; rw [List.getLast?_eq_some_getLast ne]; simp only [Option.getD_some, List.dropLast_concat_getLast ne]
/-- `q.joinpath(p)` and `q / p` are `p`, if `p` has a root, else the root of `q` and the names of `q` and `p`; `str / path` is the same with the text first. -/
def LawJoinB (join : World PS Ob → Ob × List Ob → PM Ob) (div rdiv : B2) (root tail : B1) : Prop := ∀ (E : Env) (n : Nat) (s : PS) (i j : Nat) (raw raw' : List T), 12 ≤ n → Is E s false i raw → Is E s false j raw' →
  let W := world E n; let p := Ob.path false i; let q := Ob.path false j
  ∀ m ∈ [join W (p, [q]), div W (p, q), rdiv W (q, p)], ∀ r rq l lq, Val E (root W p) s (.str r) → Val E (root W q) s (.str rq) → Val E (tail W p) s (.lst (ofT l)) → Val E (tail W q) s (.lst (ofT lq)) →
    Val E (do root W (← m)) s (.str (if rq = [] then r else rq)) ∧ Val E (do tail W (← m)) s (.lst (ofT (if rq = [] then l ++ lq else lq)))
theorem ofT_inj {a b : List T} (h : ofT a = ofT b) : a = b := by rw [← strs_ofT a, ← strs_ofT b, h]
theorem Val.str {E : Env} {s : PS} {m : PM Ob} {a b : T} (h : Val E m s (.str a)) (h' : Val E m s (.str b)) : a = b := by cases h.uniq h'; rfl
theorem Val.lst {E : Env} {s : PS} {m : PM Ob} {a b : List T} (h : Val E m s (.lst (ofT a))) (h' : Val E m s (.lst (ofT b))) : a = b := by have := h.uniq h'; injection this with e; exact ofT_inj e
theorem rtruediv_run {E : Env} {W : World PS Ob} {s : PS} {w : Bool} {i : Nat} {raw : List T} (D : Deep E 6 W) (h : Is E s w i raw) {a : Ob} {r : List T} (hl : ∀ l r', Args E s w l r' → Args E s w (a :: l) (r ++ r')) : New E (rtruediv W (.path w i, a)) s w (r ++ raw) :=
  New.of (To.try_ (c_segs2 D (hl _ _ (.path h .nil)))) (by simp)
theorem lawJoinB_proven : LawJoinB joinpath truediv rtruediv rootB tailB := by
  intro E n s i j raw raw' hn h h' W p q m hm r rq l lq v1 v2 v3 v4
  have e1 := v1.str (root_run (deep hn) h); have e2 := v2.str (root_run (deep hn) h')
  have e3 := v3.lst (tail_run (deep hn) h); have e4 := v4.lst (tail_run (deep hn) h')
  subst e1 e2 e3 e4
  have A : Args E s false [.path false j] raw' := by simpa using Args.path h' .nil
  have N : New E m s false (raw ++ raw') := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact joinpath_run (deep hn) h A
    · exact truediv_run (deep hn) h A
    · exact rtruediv_run (deep hn) h' fun l r' a => .path h a
  constructor
  · refine nb N fun k s1 l1 hk => (root_run (deep hn) hk).of ?_
    rw [pts_append]; unfold both; split <;> rfl
  · refine nb N fun k s1 l1 hk => (tail_run (deep hn) hk).of ?_
    rw [pts_append]; unfold both; split <;> rfl

/-! ### The name -/

/-- `with_name(t)` works just for a path with a name and a `t` that is not empty, not '.' and has no separator in it, else it raises ValueError; then the name is `t` and the parent is that of the path. Both flavours. -/
def LawNameB (name par : B1) (wn eq : B2) : Prop := ∀ (E : Env) (n : Nat) (s : PS) (w : Bool) (i : Nat) (raw : List T) (nm t : T), 12 ≤ n → Is E s w i raw →
  let W := world E n; let p := Ob.path w i; let m := wn W (p, .str t)
  Val E (name W p) s (.str nm) →
    if nm ≠ [] ∧ t ≠ [] ∧ t ≠ [46] ∧ sepOf w ∉ t ∧ (w = true → 47 ∉ t) then
      Val E (do name W (← m)) s (.str t) ∧ Val E (do let a ← par W (← m); let b ← par W p; eq W (a, b)) s (.bool true)
    else Refuses E s m
theorem name_empty {w : Bool} {p : Parts} (h : Text.Real w p) : nameOf p = [] ↔ p.2.2 = [] := by
  constructor
  · intro e; cases k : p.2.2 with
    | nil => rfl
    | cons a l =>
      have ne : p.2.2 ≠ [] := by rw [k]; simp
      have m := List.getLast_mem ne
      have : nameOf p = p.2.2.getLast ne := by unfold nameOf; rw [List.getLast?_eq_some_getLast ne]; rfl
      rw [this] at e; rw [e] at m
      cases w
      · obtain ⟨t, rfl⟩ := h; exact absurd rfl ((Text.parse_px t).2.2 _ m).1
      · exact absurd rfl (Text.real_names h _ m).1.1
  · intro e; unfold nameOf; rw [e]; rfl
theorem pureEq_self {E : Env} {W : World PS Ob} {s : PS} {w : Bool} {i j : Nat} {raw raw' : List T} (D : Deep E 4 W) (h : Is E s w i raw) (h' : Is E s w j raw') (e : pts w raw = pts w raw') : Val E (pureEq W (.path w i, .path w j)) s (.bool true) :=
  (pureEq_run D h h').of (by rw [e]; simp)
theorem lawNameB_proven : LawNameB name parent withName pureEq := by
  intro E n s w i raw nm t hn h W p m hv
  have e := hv.str (name_run (deep hn) h); subst e
  have L := (Text.lawKept_proven w _ (pts_real w raw)).2 t
  have R := withName_run (E := E) (deep hn) h t
  split
  · next c =>
    obtain ⟨c1, c2⟩ := c
    obtain ⟨q, hq⟩ := L.1.2 ⟨c2, fun e => c1 ((name_empty (pts_real w raw)).2 e)⟩
    rw [hq] at R; have ⟨_, q2, q3⟩ := L.2 q hq
    refine ⟨gb R fun k r s1 l1 hk e => (name_run (deep hn) hk).of (by rw [e, q2]), gb R fun k r s1 l1 hk e => gb (parent_run (deep hn) hk) fun k2 r2 s2 l2 h2 e2 => gb (parent_run (deep hn) ((h.le l1).le l2)) fun k3 r3 s3 l3 h3 e3 => pureEq_self (deep hn) (h2.le l3) h3 (by rw [e2, e3, e, q3])⟩
  · next c =>
    cases k : Text.withName w (pts w raw) t with
    | none => rw [k] at R; exact ⟨_, R⟩
    | some q => have := L.1.1 ⟨q, k⟩; exact absurd ⟨fun e => this.2 ((name_empty (pts_real w raw)).1 e), this.1⟩ c

/-! ### Parts, stem and suffix, on POSIX -/

/-- `p.parts == q.parts` just if `p == q` -/
def LawPartsB (parts : B1) (eq : B2) : Prop := ∀ (E : Env) (n : Nat) (s : PS) (i j : Nat) (raw raw' : List T), 12 ≤ n → Is E s false i raw → Is E s false j raw' →
  let W := world E n; let p := Ob.path false i; let q := Ob.path false j
  Same E s (parts W p) (parts W q) ↔ Val E (eq W (p, q)) s (.bool true)
theorem lawPartsB_proven : LawPartsB parts pureEq := by
  intro E n s i j raw raw' hn h h' W p q
  refine (Same.iff (parts_run (deep hn) h) (parts_run (deep hn) h')).trans ?_
  have V := pureEq_px (E := E) (deep hn) h h'
  constructor
  · intro e; injection e with e; exact V.of (by rw [decide_eq_true (Text.lawParts_proven _ _ (pts_real _ _) (pts_real _ _) (ofT_inj e))])
  · intro v; have := v.uniq V; injection this with e; rw [of_decide_eq_true e.symm]
/-- `p.stem + p.suffix == p.name` in both flavours. On POSIX, for a stem with a character that is no dot, and a text `b` without dots and slashes: `with_suffix('.' + b)` has that suffix, the stem and the parent of `p`. -/
def LawSuffixB (name stem suffix par : B1) (wx eq : B2) : Prop := ∀ (E : Env) (n : Nat) (s : PS) (w : Bool) (i : Nat) (raw : List T) (st : T), 12 ≤ n → Is E s w i raw →
  let W := world E n; let p := Ob.path w i; let m := fun b => wx W (p, .str (46 :: b))
  Val E (stem W p) s (.str st) → (∃ x, Val E (suffix W p) s (.str x) ∧ Val E (name W p) s (.str (st ++ x))) ∧
    (w = false → dots st ≠ [] → ∀ b, 46 ∉ b → 47 ∉ b → Val E (do suffix W (← m b)) s (.str (46 :: b)) ∧ Val E (do stem W (← m b)) s (.str st) ∧ Val E (do let a ← par W (← m b); let c ← par W p; eq W (a, c)) s (.bool true))
theorem lawSuffixB_proven : LawSuffixB name stem suffix parent withSuffix pureEq := by
  intro E n s w i raw st hn h W p m hv
  have e := hv.str (stem_run (deep hn) h); subst e
  refine ⟨⟨_, suffix_run (deep hn) h, (name_run (deep hn) h).of (by rw [Text.stem_append_suffix])⟩, ?_⟩
  rintro rfl hd b h1 h2
  have ne : (pts false raw).2.2 ≠ [] := fun e => hd (by rw [(name_empty (pts_real false raw)).2 e]; rfl)
  obtain ⟨q, e, _, q1, q2, q3⟩ := Text.withSuffix_law (px_pts raw) b h1 h2 ne hd
  have R := withSuffix_run (E := E) (deep hn) h (46 :: b)
  rw [e] at R; have R : Gives E _ s false q := R
  exact ⟨gb R fun k r s1 l1 hk e => (suffix_run (deep hn) hk).of (by rw [e, q2]), gb R fun k r s1 l1 hk e => (stem_run (deep hn) hk).of (by rw [e, q1]),
    gb R fun k r s1 l1 hk e => gb (parent_run (deep hn) hk) fun k2 r2 s2 l2 h2 e2 => gb (parent_run (deep hn) ((h.le l1).le l2)) fun k3 r3 s3 l3 h3 e3 => pureEq_self (deep hn) (h2.le l3) h3 (by rw [e2, e3, e, q3])⟩

/-! ### Equality, order and hash, in both flavours -/

/-- For two paths of one flavour just one of `p < q`, `p == q` and `q < p` is true; `>`, `<=`, `>=` say what `<` and `==` say; `==` is that of the texts, on Windows both through `str.lower`; equal paths have the same hash; `<` goes from one to the next. -/
def LawOrderB (eq : B2) (cmp : String → B2) (hash str : B1) : Prop := ∀ (E : Env) (n : Nat) (s : PS) (w : Bool) (i j : Nat) (raw raw' : List T), 12 ≤ n → Is E s w i raw → Is E s w j raw' →
  let W := world E n; let p := Ob.path w i; let q := Ob.path w j
  ∃ a b c : Bool, Val E (cmp "_ < _" W (p, q)) s (.bool a) ∧ Val E (eq W (p, q)) s (.bool b) ∧ Val E (cmp "_ < _" W (q, p)) s (.bool c) ∧
    ((a = true ∧ b = false ∧ c = false) ∨ (a = false ∧ b = true ∧ c = false) ∨ (a = false ∧ b = false ∧ c = true)) ∧
    Val E (cmp "_ > _" W (p, q)) s (.bool c) ∧ Val E (cmp "_ <= _" W (p, q)) s (.bool (a || b)) ∧ Val E (cmp "_ >= _" W (p, q)) s (.bool (c || b)) ∧
    (∃ x y, Val E (str W p) s (.str x) ∧ Val E (str W q) s (.str y) ∧ (b = true ↔ if w = true then E.low x = E.low y else x = y)) ∧
    (b = true → Same E s (hash W p) (hash W q)) ∧
    ∀ k raw3, Is E s w k raw3 → a = true → Val E (cmp "_ < _" W (q, .path w k)) s (.bool true) → Val E (cmp "_ < _" W (p, .path w k)) s (.bool true)
theorem lawOrderB_proven : LawOrderB pureEq (fun c W => order W c) pureHash pureStr := by
  intro E n s w i j raw raw' hn h h' W p q
  let K := fun r => cut (sepOf w) (norm E w (pts w r))
  have O := fun (c : String) (hc : Cmp c) {i j raw raw'} (h : Is E s w i raw) (h' : Is E s w j raw') => order_run (E := E) hc (deep hn) h h'
  have LT := fun {i j raw raw'} (h : Is E s w i raw) (h' : Is E s w j raw') => O "_ < _" (.inl rfl) h h'
  have EQ : Val E (pureEq W (p, q)) s (.bool (decide (K raw = K raw'))) := (pureEq_run (deep hn) h h').of (by
    congr 1; rw [Bool.eq_iff_iff]; simp only [beq_self_eq_true, Bool.and_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun e => by show cut _ _ = cut _ _; rw [e], Text.cut_inj⟩)
  have irr := fun a : List T => List.lt_irrefl a
  have asy : K raw < K raw' → ¬K raw' < K raw := fun a b => irr _ (List.lt_trans a b)
  have tot : ¬K raw < K raw' → ¬K raw' < K raw → K raw = K raw' := fun a b => List.le_antisymm (List.not_lt.1 b) (List.not_lt.1 a)
  have le : ∀ a b : List T, a ≤ b ↔ a < b ∨ a = b := fun a b => List.le_iff_lt_or_eq
  refine ⟨_, _, _, LT h h', EQ, LT h' h, ?_, O "_ > _" (.inr (.inr (.inl rfl))) h h', (O "_ <= _" (.inr (.inl rfl)) h h').of ?_, (O "_ >= _" (.inr (.inr (.inr rfl))) h h').of ?_, ⟨_, _, pureStr_run (deep hn) h, pureStr_run (deep hn) h', ?_⟩, ?_, ?_⟩
  · show (decide (K raw < K raw') = true ∧ decide (K raw = K raw') = false ∧ decide (K raw' < K raw) = false) ∨ (decide (K raw < K raw') = false ∧ decide (K raw = K raw') = true ∧ decide (K raw' < K raw) = false) ∨ (decide (K raw < K raw') = false ∧ decide (K raw = K raw') = false ∧ decide (K raw' < K raw) = true)
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    by_cases a : K raw < K raw'
    · exact .inl ⟨a, fun e => irr _ (e ▸ a), asy a⟩
    · by_cases b : K raw' < K raw
      · exact .inr (.inr ⟨a, fun e => irr _ (e ▸ b), b⟩)
      · exact .inr (.inl ⟨a, tot a b, b⟩)
  · show Ob.bool (decide (K raw ≤ K raw')) = .bool (decide (K raw < K raw') || decide (K raw = K raw'))
    congr 1; rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le _ _
  · show Ob.bool (decide (K raw' ≤ K raw)) = .bool (decide (K raw' < K raw) || decide (K raw = K raw'))
    congr 1; rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]; rw [le]; exact or_congr Iff.rfl eq_comm
  · rw [decide_eq_true_eq]; show cut _ _ = cut _ _ ↔ _
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := Text.cut_inj e; unfold norm at this; cases w <;> exact this
    · congr 1; unfold norm; cases w <;> exact e
  · intro e; rw [decide_eq_true_eq] at e
    exact (Same.iff (pureHash_run (deep hn) h) (pureHash_run (deep hn) h')).2 (by rw [Text.cut_inj e])
  · intro k r3 h3 a v
    have := v.uniq (LT h' h3); injection this with e
    exact (LT h h3).of (congrArg Ob.bool (decide_eq_true (List.lt_trans (of_decide_eq_true a) (of_decide_eq_true e.symm))))

/-! ### `relative_to` -/

/-- Both flavours: `p.relative_to(q)` works just if `p.is_relative_to(q)` is True, else it raises ValueError. -/
def LawRelativeB (rel : World PS Ob → Nat → Ob × Ob × Option Ob → PM Ob) (isRel : B2) : Prop := ∀ (E : Env) (n k : Nat) (s : PS) (w : Bool) (i j : Nat) (raw raw' : List T) (lq : List T), 12 ≤ n → Is E s w i raw → Is E s w j raw' →
  let W := world E n; let p := Ob.path w i; let q := Ob.path w j
  Val E (tailB W q) s (.lst (ofT lq)) → lq.length + 1 < k →
    ∃ b, Val E (isRel W (p, q)) s (.bool b) ∧ if b = true then Works s (rel W k (p, q, none)) else Refuses E s (rel W k (p, q, none))
/-- POSIX, for `p` with the root `r` and the names `l` and `q` with `rq` and `lq`. `p.is_relative_to(q)` is `r == rq` and `l` begins with `lq`; then `q / p.relative_to(q) == p`. With `walk_up=True` it works just if `r == rq` and no '..' is in `lq` after the names that `l` and `lq` have in common, else it raises ValueError; then `q / p.relative_to(q, walk_up=True)` has the root of `p`, and its names are those of `p`, if each '..' takes away the name before it. -/
def LawWalkB (rel : World PS Ob → Nat → Ob × Ob × Option Ob → PM Ob) (isRel div eq : B2) : Prop := ∀ (E : Env) (n k : Nat) (s : PS) (i j : Nat) (raw raw' : List T) (r rq : T) (l lq : List T), 12 ≤ n → Is E s false i raw → Is E s false j raw' →
  let W := world E n; let p := Ob.path false i; let q := Ob.path false j; let up := rel W k (p, q, some (.bool true))
  Val E (rootB W p) s (.str r) → Val E (rootB W q) s (.str rq) → Val E (tailB W p) s (.lst (ofT l)) → Val E (tailB W q) s (.lst (ofT lq)) → lq.length + 1 < k →
    Val E (isRel W (p, q)) s (.bool (decide (r = rq ∧ lq <+: l))) ∧ (r = rq → lq <+: l → Val E (do eq W (← div W (q, ← rel W k (p, q, none)), p)) s (.bool true)) ∧
    if r = rq ∧ dd ∉ lq.drop (Text.common l lq) then
      Val E (do rootB W (← div W (q, ← up))) s (.str r) ∧ ∃ t, Val E (do tailB W (← div W (q, ← up))) s (.lst (ofT t)) ∧ Text.tidy t = Text.tidy l
    else Refuses E s up
theorem lawRelativeB_proven : LawRelativeB relativeTo isRelativeTo := by
  intro E n k s w i j raw raw' lq hn h h' W p q v hk
  have e := v.lst (tail_run (deep hn) h'); subst e
  refine ⟨_, isRelativeTo_run (deep hn) h (.inr ⟨j, rfl, h'⟩), ?_⟩
  have R := relativeTo_run (up := none) (E := E) (deep hn) h (.inr ⟨j, rfl, h'⟩) hk
  unfold relTo walk at R
  split
  · next u => rw [ite_eq_left u] at R; exact To.works R
  · next u => simp only [Option.getD_none] at R; rw [ite_eq_right u, ite_eq_left trivial] at R; exact ⟨_, R⟩
theorem lawWalkB_proven : LawWalkB relativeTo isRelativeTo truediv pureEq := by
  intro E n k s i j raw raw' r rq l lq hn h h' W p q up v1 v2 v3 v4 hk
  have e1 := v1.str (root_run (deep hn) h); have e2 := v2.str (root_run (deep hn) h')
  have e3 := v3.lst (tail_run (deep hn) h); have e4 := v4.lst (tail_run (deep hn) h')
  subst e1 e2 e3 e4
  have hp := px_pts raw; have hq := px_pts raw'
  have R := fun u => relativeTo_run (up := u) (E := E) (deep hn) h (.inr ⟨j, rfl, h'⟩) hk
  have U := Text.under_px E hp hq
  have div : ∀ {m : PM Ob} {t : Parts}, Gives E m s false t → t.2.1 = [] → Gives E (do truediv W (q, ← m)) s false ((pts false raw').1, (pts false raw').2.1, (pts false raw').2.2 ++ t.2.2) := fun {m t} g ht =>
    gb g fun a ra s1 l1 ha ea => by
      obtain ⟨b, s2, e, l2, c, rfl, hc⟩ := truediv_run (W := W) (E := E) (deep hn) (h'.le l1) (by simpa using Args.path ha .nil : Args E s1 false [.path false a] ra)
      exact ⟨_, s2, e, l2, c, _, rfl, hc, by rw [pts_append, ea]; unfold both; rw [ite_eq_left ht]⟩
  refine ⟨(isRelativeTo_run (deep hn) h (.inr ⟨j, rfl, h'⟩)).of (by congr 1; rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact U), fun a b => ?_, ?_⟩
  · have T := Text.relTo_px E hp hq false
    obtain ⟨t, ht⟩ := T.1.2 ⟨a, b⟩
    have R := R none; simp only [Option.getD_none] at R; rw [ht] at R
    have e := T.2 t ht
    have cl : Text.common (pts false raw).2.2 (pts false raw').2.2 = (pts false raw').2.2.length := by
      have c := (Text.common_spec (pts false raw).2.2 (pts false raw').2.2).2.2
      exact Nat.le_antisymm c.1 ((c.2 _ (Nat.le_refl _)).1 (by rw [List.take_length]; exact b))
    rw [cl, Nat.sub_self] at e
    have D := div R (by rw [e])
    show Val E (do pureEq W (← truediv W (q, ← relativeTo W k (p, q, none)), p)) s _
    rw [← bb]
    refine gb D fun c rc s1 l1 hc ec => pureEq_self (deep hn) hc (h.le l1) ?_
    rw [ec, e]; dsimp only
    have e0 : (pts false raw').1 = (pts false raw).1 := by rw [hq.1, hp.1]
    have := List.prefix_iff_eq_append.1 b
    rw [e0, ← a]; simp only [List.replicate_zero, List.nil_append]; rw [this]
  · have T := Text.relTo_px E hp hq true
    have R := R (some true); simp only [Option.getD_some] at R
    split
    · next c =>
      obtain ⟨t, ht⟩ := T.1.2 c
      rw [ht] at R
      have e := T.2 t ht
      have D := div R (by rw [e])
      constructor
      · rw [← bb]; exact gb D fun a ra s1 l1 ha ea => (root_run (deep hn) ha).of (by rw [ea, c.1])
      · refine ⟨_, by rw [← bb]; exact gb D fun a ra s1 l1 ha ea => (tail_run (deep hn) ha).of (by rw [ea]), ?_⟩
        rw [e]; exact Text.tidy_walk _ _ c.2
    · next c =>
      cases x : relTo E false true (pts false raw) (pts false raw') with
      | ok t => exact absurd (T.1.1 ⟨t, x⟩) c
      | error t => rw [x] at R; exact ⟨t, R⟩
end PyLean.TextLibs.Pl.Obj
