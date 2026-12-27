import PyLean.TextLibs.Pp.Spec

/-!
How a call is bound to the parameters of a function, and what the signatures of Lib/pprint.py make of it: the defaults of `pprint`, `pformat`, `pp` and
`PrettyPrinter.__init__`. Then `_safe_key.__init__`, over the slots of all keys.
-/

namespace PyLean.TextLibs.Pp

open PyLean PyLean.CoreLibs.Cli

section
variable {O : Type}

/-- A signature: the parameters that may be given by position and those that may not, with their defaults; `*args`; `**kwargs`. -/
structure Sig (O : Type) where
  pos : List (T × Option O) := []
  kwonly : List (T × Option O) := []
  star : Bool := false
  dstar : Bool := false
abbrev Slots (O : Type) := List (T × Option O)

/-- The arguments by position go to the first parameters. -/
def start : Slots O → List O → Slots O
  | [], _ => []
  | (n, _) :: r, [] => (n, none) :: start r []
  | (n, _) :: r, a :: q => (n, some a) :: start r q
/-- One keyword after another: refused if the parameter has a value, or if there is no such parameter and no `**kwargs`. -/
def fill (dstar : Bool) : List (T × O) → Slots O × List (T × O) → Option (Slots O × List (T × O))
  | [], s => some s
  | (k, v) :: r, (sl, x) => match sl.lookup k with
    | some (some _) => none
    | some none => fill dstar r (sl.map fun p => if p.1 = k then (p.1, some v) else p, x)
    | none => if dstar = true then fill dstar r (sl, x ++ [(k, v)]) else none
/-- The defaults, for what has no value; refused if there is none. -/
def complete : Slots O → Slots O → Option (List O)
  | (_, d) :: r, (_, v) :: q => match v.or d, complete r q with
    | some a, some l => some (a :: l)
    | _, _ => none
  | _, _ => some []
/-- What `f(*args, **kw)` gives to the parameters, to `*args` and to `**kwargs`; `none` is a TypeError. -/
def bindCall (g : Sig O) (args : List O) (kw : List (T × O)) : Option (List O × List O × List (T × O)) :=
  match fill g.dstar kw (start g.pos args ++ g.kwonly.map fun p => (p.1, none), []) with
  | none => none
  | some (sl, x) =>
    if g.star = false ∧ args.length > g.pos.length then none
    else match complete (g.pos ++ g.kwonly) sl with
      | none => none
      | some l => some (l, args.drop g.pos.length, x)

/-! ### What the loop over the keywords comes to -/

def names (sl : Slots O) : List T := sl.map (·.1)
/-- A keyword that is taken. -/
def takes (d : Bool) (sl : Slots O) (k : T) : Bool := match sl.lookup k with
  | some (some _) => false
  | some none => true
  | none => d

theorem lookup_none {β : Type} {k : T} : ∀ {l : List (T × β)}, l.lookup k = none ↔ k ∉ l.map (·.1)
  | [] => by simp
  | (a, b) :: r => by
    rw [List.lookup_cons]
    by_cases h : k = a
    · subst h; simp
    · have : (k == a) = false := by simpa using h
      rw [this]; simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun e => ⟨h, lookup_none.1 e⟩, fun e => lookup_none.2 e.2⟩
theorem lookup_set {k k' : T} {v : O} (h : k' ≠ k) : ∀ sl : Slots O, (sl.map fun p => if p.1 = k then (p.1, some v) else p).lookup k' = sl.lookup k'
  | [] => rfl
  | (a, b) :: r => by
    rw [List.map_cons, List.lookup_cons]
    by_cases e : a = k
    · subst e
      have : (k' == a) = false := by simpa using h
      simp only [if_true, List.lookup_cons, this]; exact lookup_set h r
    · simp only [e, if_false, List.lookup_cons]
      rw [lookup_set h r]
theorem names_set {k : T} {v : O} (sl : Slots O) : names (sl.map fun p => if p.1 = k then (p.1, some v) else p) = names sl := by
  unfold names; rw [List.map_map]; refine List.map_congr_left fun p _ => ?_
  show (if p.1 = k then _ else _ : T × Option O).1 = _; split <;> rfl

theorem lookup_mem {β : Type} {k : T} {v : β} : ∀ {l : List (T × β)}, (l.map (·.1)).Nodup → (k, v) ∈ l → l.lookup k = some v
  | (a, b) :: r, hn, h => by
    rw [List.lookup_cons]
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with e | h
    · cases e; simp
    · have : k ≠ a := fun e => hn.1 (e ▸ List.mem_map_of_mem (f := (·.1)) h)
      have : (k == a) = false := by simpa using this
      rw [this]; exact lookup_mem hn.2 h

theorem fill_eq (d : Bool) : ∀ (kw : List (T × O)) (sl : Slots O) (x : List (T × O)), (kw.map (·.1)).Nodup → (names sl).Nodup →
    fill d kw (sl, x) = if ∀ p ∈ kw, takes d sl p.1 = true then
      some (sl.map fun p => (p.1, p.2.or (kw.lookup p.1)), x ++ kw.filter fun p => !(names sl).contains p.1) else none
  | [], sl, x, _, _ => by
    rw [fill, if_pos (by simp)]; simp
  | (k, v) :: r, sl, x, hk, hn => by
    rw [List.map_cons, List.nodup_cons] at hk
    have ne : ∀ p ∈ r, p.1 ≠ k := fun p hp e => hk.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hp)
    rw [fill]
    cases h : sl.lookup k with
    | none =>
      have nk : k ∉ names sl := lookup_none.1 h
      dsimp only
      cases d with
      | false => rw [if_neg (by decide), if_neg]; intro H; have := H (k, v) (by simp); simp [takes, h] at this
      | true =>
        rw [if_pos rfl, fill_eq true r sl _ hk.2 hn]
        have e : (∀ p ∈ (k, v) :: r, takes true sl p.1 = true) ↔ ∀ p ∈ r, takes true sl p.1 = true := by
          rw [List.forall_mem_cons]; exact and_iff_right (by simp [takes, h])
        simp only [e]
        congr 3
        · refine List.map_congr_left fun p hp => ?_
          have : (p.1 == k) = false := by simpa using fun e : p.1 = k => nk (e ▸ List.mem_map_of_mem (f := (·.1)) hp)
          rw [List.lookup_cons, this]
        · rw [List.filter_cons_of_pos (by simpa using nk), List.append_assoc]; rfl
    | some o =>
      cases o with
      | some w => dsimp only; rw [if_neg]; intro H; have := H (k, v) (by simp); simp [takes, h] at this
      | none =>
        dsimp only
        have mk : k ∈ names sl := by
          apply Classical.byContradiction; intro e; have := lookup_none.2 e; rw [h] at this; exact absurd this (by simp)
        rw [fill_eq d r _ _ hk.2 (by rw [names_set]; exact hn), names_set]
        have e : (∀ p ∈ (k, v) :: r, takes d sl p.1 = true) ↔ ∀ p ∈ r, takes d (sl.map fun p => if p.1 = k then (p.1, some v) else p) p.1 = true := by
          rw [List.forall_mem_cons, and_iff_right (by simp [takes, h])]
          refine forall_congr' fun p => forall_congr' fun hp => ?_
          unfold takes; rw [lookup_set (ne p hp)]
        simp only [e]
        congr 3
        · rw [List.map_map]
          refine List.map_congr_left fun p hp => ?_
          show ((if p.1 = k then (p.1, some v) else p : T × Option O).1, _) = _
          rw [List.lookup_cons]
          by_cases e : p.1 = k
          · have : p.2 = none := by
              have := lookup_mem hn (k := p.1) (v := p.2) hp
              rw [e, h] at this; exact (Option.some.inj this).symm
            have r0 : r.lookup k = none := lookup_none.2 hk.1
            simp [Function.comp, e, this]
          · have : (p.1 == k) = false := by simpa using e
            simp [Function.comp, e]
            split <;> simp_all
        · rw [List.filter_cons_of_neg (by simpa using mk)]

theorem start_names : ∀ (ps : Slots O) (args : List O), names (start ps args) = names ps
  | [], _ => rfl
  | (_, _) :: r, [] => by simp only [start, names, List.map_cons]; exact congrArg _ (start_names r [])
  | (_, _) :: r, _ :: q => by simp only [start, names, List.map_cons]; exact congrArg _ (start_names r q)
theorem lookup_app {β : Type} (k : T) : ∀ l l' : List (T × β), (l ++ l').lookup k = (l.lookup k).or (l'.lookup k)
  | [], _ => by simp
  | (a, b) :: r, l' => by
    rw [List.cons_append, List.lookup_cons, List.lookup_cons]
    cases k == a
    · exact lookup_app k r l'
    · rfl
/-- A name of a parameter by position is taken by a keyword only if no argument went to it. -/
theorem lookup_start (k : T) : ∀ (ps : Slots O) (args : List O), (names ps).Nodup →
    ((∃ v, (start ps args).lookup k = some (some v)) ↔ ∃ i, (names ps)[i]? = some k ∧ i < args.length)
  | [], _, _ => by simp [start, names]
  | (n, d) :: r, args, hn => by
    have hn' := List.nodup_cons.1 (show (n :: names r).Nodup from hn)
    have step : ∀ q : List O, (∃ i, (names ((n, d) :: r))[i]? = some k ∧ i < (q.length + 1)) ↔ n = k ∨ ∃ i, (names r)[i]? = some k ∧ i < q.length := fun q => by
      constructor
      · rintro ⟨_ | i, h1, h2⟩
        · exact .inl (by simpa [names] using h1)
        · exact .inr ⟨i, by simpa [names] using h1, by omega⟩
      · rintro (rfl | ⟨i, h1, h2⟩)
        · exact ⟨0, by simp [names], by omega⟩
        · exact ⟨i + 1, by simpa [names] using h1, by omega⟩
    by_cases h : k = n
    · subst h
      cases args with
      | nil => simp [start]
      | cons a q => simp only [start, List.lookup_cons, beq_self_eq_true, List.length_cons, step q]; simp
    · have e : (k == n) = false := by simpa using h
      have h' : n ≠ k := fun e => h e.symm
      cases args with
      | nil =>
        have := lookup_start k r [] hn'.2
        simp only [start, List.lookup_cons, e]; rw [this]; simp
      | cons a q => simp only [start, List.lookup_cons, e, List.length_cons, step q, h', false_or]; exact lookup_start k r q hn'.2

/-- The call has a value for each parameter that needs one and none that has no place. -/
def Binds (g : Sig O) (args : List O) (kw : List (T × O)) : Prop :=
  (∀ p ∈ kw, (p.1 ∈ names g.pos ∨ p.1 ∈ names g.kwonly ∨ g.dstar = true) ∧ ∀ i, (names g.pos)[i]? = some p.1 → args.length ≤ i) ∧
  (g.star = true ∨ args.length ≤ g.pos.length)
theorem bindCall_eq (g : Sig O) (args : List O) (kw : List (T × O)) (hk : (kw.map (·.1)).Nodup) (hn : (names (g.pos ++ g.kwonly)).Nodup) :
    (Binds g args kw → bindCall g args kw = (complete (g.pos ++ g.kwonly) ((start g.pos args ++ g.kwonly.map fun p : T × Option O => (p.1, (none : Option O))).map fun p : T × Option O => (p.1, p.2.or (kw.lookup p.1)))).map
      fun l => (l, args.drop g.pos.length, kw.filter fun p => !(names (g.pos ++ g.kwonly)).contains p.1)) ∧ (¬Binds g args kw → bindCall g args kw = none) := by
  have hN : names (start g.pos args ++ g.kwonly.map fun p => (p.1, none)) = names (g.pos ++ g.kwonly) := by
    have e : names (g.kwonly.map fun p => (p.1, (none : Option O))) = names g.kwonly := by simp [names, Function.comp_def]
    have a := start_names g.pos args
    unfold names at a e ⊢
    rw [List.map_append, List.map_append, a, e]
  have hp : (names g.pos).Nodup := by unfold names at hn ⊢; rw [List.map_append] at hn; exact (List.nodup_append.1 hn).1
  have key : ∀ k, takes g.dstar (start g.pos args ++ g.kwonly.map fun p => (p.1, none)) k = true ↔
      ((k ∈ names g.pos ∨ k ∈ names g.kwonly ∨ g.dstar = true) ∧ ∀ i, (names g.pos)[i]? = some k → args.length ≤ i) := fun k => by
    have h1 := lookup_start k g.pos args hp
    have hneg : (∀ i, (names g.pos)[i]? = some k → args.length ≤ i) ↔ ¬∃ v, (start g.pos args).lookup k = some (some v) := by
      rw [h1]; simp only [not_exists, not_and, Nat.not_lt]
    have h0 : k ∈ names g.pos ↔ (start g.pos args).lookup k ≠ none := by
      rw [← start_names g.pos args, Ne, lookup_none]; exact Classical.not_not.symm
    have h2 : ∀ l : Slots O, (l.map fun p => (p.1, (none : Option O))).lookup k = if k ∈ names l then some none else none := fun l => by
      induction l with
      | nil => simp [names]
      | cons a r ih =>
        rw [List.map_cons, List.lookup_cons]
        by_cases e : k = a.1
        · simp [names, e]
        · have : (k == a.1) = false := by simpa using e
          rw [this]; dsimp only; rw [ih]
          have : k ∈ names (a :: r) ↔ k ∈ names r := by simp [names, e]
          by_cases m : k ∈ names r
          · rw [if_pos m, if_pos (this.2 m)]
          · rw [if_neg m, if_neg (fun h => m (this.1 h))]
    rw [hneg, h0]
    unfold takes
    rw [lookup_app, h2]
    cases (start g.pos args).lookup k with
    | some o => cases o <;> simp
    | none => by_cases e : k ∈ names g.kwonly <;> simp [e]
  have hF : Binds g args kw ↔ (∀ p ∈ kw, takes g.dstar (start g.pos args ++ g.kwonly.map fun p => (p.1, none)) p.1 = true) ∧ ¬(g.star = false ∧ args.length > g.pos.length) := by
    unfold Binds
    refine and_congr (forall_congr' fun p => forall_congr' fun _ => (key p.1).symm) ?_
    cases g.star <;> simp
  unfold bindCall
  rw [fill_eq _ _ _ _ hk (by rw [hN]; exact hn), hN]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := hF.1 h
    rw [if_pos h1]; dsimp only; rw [if_neg h2]
    cases complete (g.pos ++ g.kwonly) _ <;> rfl
  · intro h
    by_cases h1 : ∀ p ∈ kw, takes g.dstar (start g.pos args ++ g.kwonly.map fun p => (p.1, none)) p.1 = true
    · rw [if_pos h1]; dsimp only; rw [if_pos (Classical.byContradiction fun h2 => h (hF.2 ⟨h1, h2⟩))]
    · rw [if_neg h1]
theorem start_cons (n : T) (d : Option O) (r : Slots O) (args : List O) : start ((n, d) :: r) args = (n, args[0]?) :: start r (args.drop 1) := by cases args <;> simp [start]
end

/-! ### The signatures -/

/-- The argument for the parameter `n`, the `i`th by position. -/
def arg {O : Type} (args : List O) (kw : List (T × O)) (i : Nat) (n : String) : Option O := args[i]?.or (kw.lookup (cs n))
/-- The argument for a parameter that is only given by its name. -/
def kwarg {O : Type} (kw : List (T × O)) (n : String) : Option O := kw.lookup (cs n)

section
variable {U O : Type} (W : World U O) (F : Front U O)
/-- `*, compact=False, expand=False, sort_dicts=True, underscore_numbers=False`, in all three signatures -/
def flags : Slots O := [(cs "compact", some (W.bool false)), (cs "expand", some (W.bool false)), (cs "sort_dicts", some (W.bool true)), (cs "underscore_numbers", some (W.bool false))]
/-- `pprint(object, stream=None, indent=1, width=80, depth=None, *, ...)`, :46-48 -/
def pprintSig : Sig O := { pos := [(cs "object", none), (cs "stream", some W.none), (cs "indent", some (W.int 1)), (cs "width", some (W.int 80)), (cs "depth", some W.none)], kwonly := flags W }
/-- `pformat(object, indent=1, width=80, depth=None, *, ...)`, :57-59 -/
def pformatSig : Sig O := { pos := [(cs "object", none), (cs "indent", some (W.int 1)), (cs "width", some (W.int 80)), (cs "depth", some W.none)], kwonly := flags W }
/-- `pp(object, *args, sort_dicts=False, **kwargs)`, :66 -/
def ppSig : Sig O := { pos := [(cs "object", none)], kwonly := [(cs "sort_dicts", some (W.bool false))], star := true, dstar := true }
/-- `PrettyPrinter.__init__(self, indent=1, width=80, depth=None, stream=None, *, ...)`, :115-117, behind `self` -/
def initSig : Sig O := { pos := [(cs "indent", some (W.int 1)), (cs "width", some (W.int 80)), (cs "depth", some W.none), (cs "stream", some W.none)], kwonly := flags W }

/-- What a call that does not fit raises. The text is not modelled. -/
def refused : PyExc := .typeError "~arguments"
/-- `pprint(*args, **kw)` -/
def pprintCall (args : List O) (kw : List (T × O)) : M U O Unit := match bindCall (pprintSig W) args kw with
  | some ([o, st, i, w, d, c, e, so, u], _, _) => pprintF F o ⟨i, w, d, st, c, e, so, u⟩
  | _ => raise refused
/-- `pformat(*args, **kw)` -/
def pformatCall (args : List O) (kw : List (T × O)) : M U O O := match bindCall (pformatSig W) args kw with
  | some ([o, i, w, d, c, e, so, u], _, _) => pformatF W F o ⟨i, w, d, W.none, c, e, so, u⟩
  | _ => raise refused
/-- `pp(*args, **kw)` -/
def ppCall (args : List O) (kw : List (T × O)) : M U O Unit := match bindCall (ppSig W) args kw with
  | some ([o, so], rest, x) => ppF F o rest so x
  | _ => raise refused
/-- `PrettyPrinter(*args, **kw)`, but for the new object -/
def initCall (args : List O) (kw : List (T × O)) : M U O Unit := match bindCall (initSig W) args kw with
  | some ([i, w, d, st, c, e, so, u], _, _) => initB W ⟨i, w, d, st, c, e, so, u⟩
  | _ => raise refused

/-- What `pprint(*args, **kw)` does, for arguments by position and keywords, all different, as in every call. -/
def PprintSpec (f : List O → List (T × O) → M U O Unit) : Prop := ∀ (args : List O) (kw : List (T × O)), (kw.map (·.1)).Nodup →
  (∀ o, arg args kw 0 "object" = some o → Binds (pprintSig W) args kw → f args kw = pprintF F o {
      stream := (arg args kw 1 "stream").getD W.none, indent := (arg args kw 2 "indent").getD (W.int 1), width := (arg args kw 3 "width").getD (W.int 80)
      depth := (arg args kw 4 "depth").getD W.none, compact := (kwarg kw "compact").getD (W.bool false), expand := (kwarg kw "expand").getD (W.bool false)
      sort := (kwarg kw "sort_dicts").getD (W.bool true), underscore := (kwarg kw "underscore_numbers").getD (W.bool false) }) ∧
  (¬Binds (pprintSig W) args kw ∨ arg args kw 0 "object" = none → f args kw = raise refused)
def PformatSpec (f : List O → List (T × O) → M U O O) : Prop := ∀ (args : List O) (kw : List (T × O)), (kw.map (·.1)).Nodup →
  (∀ o, arg args kw 0 "object" = some o → Binds (pformatSig W) args kw → f args kw = pformatF W F o {
      indent := (arg args kw 1 "indent").getD (W.int 1), width := (arg args kw 2 "width").getD (W.int 80), depth := (arg args kw 3 "depth").getD W.none, stream := W.none
      compact := (kwarg kw "compact").getD (W.bool false), expand := (kwarg kw "expand").getD (W.bool false)
      sort := (kwarg kw "sort_dicts").getD (W.bool true), underscore := (kwarg kw "underscore_numbers").getD (W.bool false) }) ∧
  (¬Binds (pformatSig W) args kw ∨ arg args kw 0 "object" = none → f args kw = raise refused)
/-- `pprint` gets the object, the other arguments by position, `sort_dicts`, which is False if it is not given, and the other keywords. -/
def PpSpec (f : List O → List (T × O) → M U O Unit) : Prop := ∀ (args : List O) (kw : List (T × O)), (kw.map (·.1)).Nodup →
  (∀ o, arg args kw 0 "object" = some o → Binds (ppSig W) args kw → f args kw =
      F.call (o :: args.drop 1) ((cs "sort_dicts", (kwarg kw "sort_dicts").getD (W.bool false)) :: kw.filter fun p => !decide (p.1 = cs "object" ∨ p.1 = cs "sort_dicts"))) ∧
  (¬Binds (ppSig W) args kw ∨ arg args kw 0 "object" = none → f args kw = raise refused)
def InitSpec (f : List O → List (T × O) → M U O Unit) : Prop := ∀ (args : List O) (kw : List (T × O)), (kw.map (·.1)).Nodup →
  (Binds (initSig W) args kw → f args kw = initB W {
      indent := (arg args kw 0 "indent").getD (W.int 1), width := (arg args kw 1 "width").getD (W.int 80), depth := (arg args kw 2 "depth").getD W.none
      stream := (arg args kw 3 "stream").getD W.none, compact := (kwarg kw "compact").getD (W.bool false), expand := (kwarg kw "expand").getD (W.bool false)
      sort := (kwarg kw "sort_dicts").getD (W.bool true), underscore := (kwarg kw "underscore_numbers").getD (W.bool false) }) ∧
  (¬Binds (initSig W) args kw → f args kw = raise refused)
/-- With `pprint` itself for the name `pprint`: `pp(o)` and `pprint(o)` make a PrettyPrinter with the same arguments but for `sort_dicts`. -/
def PpPrintLaw : Prop := (∀ args kw, F.call args kw = pprintCall W F args kw) → ∀ o : O,
  pprintCall W F [o] [] = pprintF F o ⟨W.int 1, W.int 80, W.none, W.none, W.bool false, W.bool false, W.bool true, W.bool false⟩ ∧
  ppCall W F [o] [] = pprintF F o ⟨W.int 1, W.int 80, W.none, W.none, W.bool false, W.bool false, W.bool false, W.bool false⟩
theorem ppPrintLaw : PpPrintLaw W F := by
  intro h o
  refine ⟨rfl, ?_⟩
  show F.call _ _ = _
  rw [h]; rfl

theorem callLaw : PprintSpec W F (pprintCall W F) ∧ PformatSpec W F (pformatCall W F) ∧ PpSpec W F (ppCall W F) ∧ InitSpec W (initCall W) := by
  have n1 : (names ((pprintSig W).pos ++ (pprintSig W).kwonly)).Nodup := by simp only [pprintSig, flags, names, List.map_cons, List.cons_append, List.nil_append, List.map_nil]; decide
  have n2 : (names ((pformatSig W).pos ++ (pformatSig W).kwonly)).Nodup := by simp only [pformatSig, flags, names, List.map_cons, List.cons_append, List.nil_append, List.map_nil]; decide
  have n3 : (names ((ppSig W).pos ++ (ppSig W).kwonly)).Nodup := by simp only [ppSig, names, List.map_cons, List.cons_append, List.nil_append, List.map_nil]; decide
  have n4 : (names ((initSig W).pos ++ (initSig W).kwonly)).Nodup := by simp only [initSig, flags, names, List.map_cons, List.cons_append, List.nil_append, List.map_nil]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro args kw hk
    have b := bindCall_eq _ args kw hk n1
    refine ⟨fun o ho h => ?_, fun h => ?_⟩
    · unfold pprintCall; rw [b.1 h]
      unfold arg at ho
      simp [pprintSig, flags, start_cons, start, complete, ho, arg, kwarg]
    · unfold pprintCall
      by_cases hf : Binds (pprintSig W) args kw
      · rw [b.1 hf]
        have ho := h.resolve_left (fun h => h hf)
        unfold arg at ho
        simp [pprintSig, flags, start_cons, start, complete, ho]
      · rw [b.2 hf]
  · intro args kw hk
    have b := bindCall_eq _ args kw hk n2
    refine ⟨fun o ho h => ?_, fun h => ?_⟩
    · unfold pformatCall; rw [b.1 h]
      unfold arg at ho
      simp [pformatSig, flags, start_cons, start, complete, ho, arg, kwarg]
    · unfold pformatCall
      by_cases hf : Binds (pformatSig W) args kw
      · rw [b.1 hf]
        have ho := h.resolve_left (fun h => h hf)
        unfold arg at ho
        simp [pformatSig, flags, start_cons, start, complete, ho]
      · rw [b.2 hf]
  · intro args kw hk
    have b := bindCall_eq _ args kw hk n3
    refine ⟨fun o ho h => ?_, fun h => ?_⟩
    · unfold ppCall; rw [b.1 h]
      unfold arg at ho
      simp [ppSig, start_cons, start, complete, ho, arg, kwarg, ppF, names]
    · unfold ppCall
      by_cases hf : Binds (ppSig W) args kw
      · rw [b.1 hf]
        have ho := h.resolve_left (fun h => h hf)
        unfold arg at ho
        simp [ppSig, start_cons, start, complete, ho]
      · rw [b.2 hf]
  · intro args kw hk
    have b := bindCall_eq _ args kw hk n4
    refine ⟨fun h => ?_, fun h => ?_⟩
    · unfold initCall; rw [b.1 h]
      simp [initSig, flags, start_cons, start, complete, arg, kwarg]
    · unfold initCall; rw [b.2 h]
end

/-! ### `_safe_key` over its slots -/

/-- What is in the slot `obj` of each `_safe_key`, if anything; the number of the next new one; and everything else. -/
structure Keys (S O : Type) where
  slot : Nat → Option O
  next : Nat
  rest : S
abbrev KM (U O α : Type) := XM PyExc (Keys (PS U O) O) α

section
variable {U O : Type} (W : World U O)
def onRest {α : Type} (m : M U O α) : KM U O α := fun k => ((m k.rest).1, { k with rest := (m k.rest).2 })
/-- `__init__`, :98-99 -/
def keyInit (k : Nat) (o : O) : KM U O Unit := fun s => (.ok (), { s with slot := fun j => if j = k then some o else s.slot j })
/-- `self.obj` -/
def readObj (k : Nat) : KM U O O := fun s => match s.slot k with
  | some o => (.ok o, s)
  | none => (.error (.named "AttributeError" "~obj"), s)
/-- `_safe_key(o)` -/
def newKey (o : O) : KM U O Nat := fun s => (do keyInit s.next o; return s.next : KM U O Nat) { s with slot := fun j => if j = s.next then none else s.slot j, next := s.next + 1 }
/-- `__lt__`, :101-106 -/
def keyLt (a b : Nat) : KM U O O := tryX (do
    let x ← readObj a
    let y ← readObj b
    onRest (W.lt x y)) fun e => if W.isTypeError e = true then some (do
    let s ← onRest (W.typeStr (← readObj a))
    let i := W.id (← readObj a)
    let t ← onRest (W.typeStr (← readObj b))
    let j := W.id (← readObj b)
    return W.bool (ltPair s i t j)) else none
/-- `_safe_tuple`, :109-111 -/
def keyTuple (t : O) : KM U O (Nat × Nat) := do
  let a ← newKey (← onRest (W.item t 0))
  let b ← newKey (← onRest (W.item t 1))
  return (a, b)

/-- `__init__` puts `obj` into the slot of this key, and does nothing else. -/
def KeyInitSpec (f : Nat → O → KM U O Unit) : Prop := ∀ k o s, ∃ s', f k o s = (.ok (), s') ∧ s'.slot k = some o ∧ (∀ j, j ≠ k → s'.slot j = s.slot j) ∧ s'.next = s.next ∧ s'.rest = s.rest
/-- What `__init__` leaves is all that `__lt__` and `_safe_tuple` need: the first is `safeLt` of the two objects, the second gives new keys for the two items. -/
def KeySlots : Prop := KeyInitSpec (U := U) (O := O) keyInit ∧
  (∀ a b x y s, s.slot a = some x → s.slot b = some y → keyLt W a b s = ((safeLt W x y s.rest).1, { s with rest := (safeLt W x y s.rest).2 })) ∧
  (∀ t s, ∃ s', (keyTuple W t s).2 = s' ∧ s'.rest = (safeTuple W t s.rest).2 ∧ (∀ j, j < s.next → s'.slot j = s.slot j) ∧
    match (safeTuple W t s.rest).1 with
    | .error e => (keyTuple W t s).1 = .error e
    | .ok (a, b) => (keyTuple W t s).1 = .ok (s.next, s.next + 1) ∧ s'.slot s.next = some a ∧ s'.slot (s.next + 1) = some b)
theorem keySlots : KeySlots W := by
  refine ⟨fun k o s => ⟨_, rfl, by simp, fun j h => by simp [h], rfl, rfl⟩, fun a b x y s ha hb => ?_, fun t s => ⟨_, rfl, ?_⟩⟩
  · have ra : ∀ r : PS U O, readObj a { slot := s.slot, next := s.next, rest := r } = (.ok x, { slot := s.slot, next := s.next, rest := r }) := fun r => by unfold readObj; simp only [ha]
    have rb : ∀ r : PS U O, readObj b { slot := s.slot, next := s.next, rest := r } = (.ok y, { slot := s.slot, next := s.next, rest := r }) := fun r => by unfold readObj; simp only [hb]
    have ra' : readObj a s = (.ok x, s) := ra s.rest
    have rb' : readObj b s = (.ok y, s) := rb s.rest
    unfold keyLt safeLt tryX exceptX
    simp only [bind_run, ra', rb', onRest]
    rcases h : W.lt x y s.rest with ⟨e | r, s1⟩
    · dsimp only
      by_cases he : W.isTypeError e = true
      · simp only [he, if_true, bind_run, ra, onRest]
        rcases W.typeStr x s1 with ⟨e | t1, s2⟩
        · rfl
        · dsimp only
          simp only [ra, rb]
          rcases W.typeStr y s2 with ⟨e | t2, s3⟩
          · rfl
          · dsimp only; simp only [rb]; rfl
      · simp only [he, if_false]; rfl
    · rfl
  · unfold keyTuple safeTuple
    simp only [bind_run, onRest]
    rcases W.item t 0 s.rest with ⟨e | a, s1⟩
    · exact ⟨rfl, fun _ _ => rfl, rfl⟩
    · dsimp only [newKey, keyInit, bind_run, pure_run]
      rcases W.item t 1 s1 with ⟨e | b, s2⟩
      · refine ⟨rfl, fun j h => ?_, rfl⟩
        have : j ≠ s.next := by omega
        simp [this]
      · refine ⟨rfl, fun j h => ?_, rfl, ?_, ?_⟩
        · have : j ≠ s.next := by omega
          have : j ≠ s.next + 1 := by omega
          simp [*]
        · simp
        · simp
end

end PyLean.TextLibs.Pp
