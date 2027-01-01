import PyLean.CoreLibs.Cnw.Proofs

/-! Cnw: the laws as a whole, and that they leave one answer. -/

namespace PyLean.CoreLibs.Cnw
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Cmk (Unit2 unitsOf Con Code St)

section
variable {O S : Type} [DecidableEq O] (W : World O S)
theorem plus_len (vars cells free : List O) : (plusKinds W vars cells free).length = (plusNames W vars cells free).length ∧ (plusNames W vars cells free).length ≤ vars.length + cells.length + free.length := by
  have := own_le (W := W) vars cells
  refine ⟨by simp [plusKinds, plusNames], by simp [plusNames]; omega⟩
theorem pos_ok (file : T) (a : Args O) (s : St O S) : let r := pos_ W file a s
    (¬(IsTuple W a.varnames ∧ IsTuple W a.cellvars ∧ IsTuple W a.freevars) → r = some (.error ("SystemError", file ++ cs ":787: bad argument to internal function"), s)) ∧
    ∀ vars cells free, Items W s a.varnames vars → Items W s a.cellvars cells → Items W s a.freevars free →
      let total := vars.length + cells.length + free.length
      let names := plusNames W vars cells free
      let kinds := plusKinds W vars cells free
      let exc := pending W vars cells
      (∀ x, W.newTuple total s.out = (none, x) → r = some (.error ("MemoryError", []), { s with out := x })) ∧
      ∀ tn x1, W.newTuple total s.out = (some tn, x1) →
      (∀ x, W.newBytes total x1 = (none, x) → r = some (.error ("MemoryError", []), { s with out := x })) ∧
      ∀ tk x2, W.newBytes total x1 = (some tk, x2) →
      (a.flags % 2 = 1 → Sized W a vars.length total names kinds tn tk exc s x2 r) ∧
      (a.flags % 2 = 0 →
        (a.code = none ∨ (∃ c, a.code = some c ∧ W.isBytes c = false) → r = none) ∧
        ∀ c l, a.code = some c → W.isBytes c = true → Clears W.caches (unitsOf (s.byt c)) 0 0 l →
          ((∀ p : Int, p ∈ l → 0 ≤ p ∧ p < names.length) → Sized W a vars.length total names (hide kinds l) tn tk exc s x2 r) ∧
          ∀ pre p post, l = pre ++ p :: post → (∀ p : Int, p ∈ pre → 0 ≤ p ∧ p < names.length) →
            ((names.length : Int) ≤ p → r = some (.error ("ValueError", cs "code: LOAD_FAST_AND_CLEAR oparg " ++ cs (toString p) ++ cs " out of range"), { s with out := x2 })) ∧ (p < 0 → r = none)) := by
  dsimp only
  refine ⟨fun h => ?_, fun vars cells free hv hc hf => ?_⟩
  · unfold pos_
    rw [if_pos]
    rw [bad_iff, bad_iff, bad_iff]
    by_cases a1 : IsTuple W a.varnames
    · by_cases a2 : IsTuple W a.cellvars
      · exact .inr (.inr fun a3 => h ⟨a1, a2, a3⟩)
      · exact .inr (.inl a2)
    · exact .inl a1
  · have hv := items_ok hv; have hc := items_ok hc; have hf := items_ok hf
    have len := plus_len W vars cells free
    have lo := loops_ok (W := W) vars cells free
    dsimp only at lo
    unfold pos_
    rw [if_neg (by rw [hv.2, hc.2, hf.2]; decide), hv.1, hc.1, hf.1]
    dsimp only
    rcases W.newTuple (vars.length + cells.length + free.length) s.out with ⟨_ | tn, x1⟩
    · exact ⟨fun _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    refine ⟨fun _ h => by (cases h), fun _ _ h => ?_⟩
    cases h; dsimp only
    rcases W.newBytes (vars.length + cells.length + free.length) x1 with ⟨_ | tk, x2⟩
    · exact ⟨fun _ h => by cases h; rfl, fun _ _ h => by cases h⟩
    refine ⟨fun _ h => by (cases h), fun _ _ h => ?_⟩
    cases h; dsimp only
    rw [lo.2.2, lo.2.1, lo.1]
    dsimp only
    refine ⟨fun o => ?_, fun o => ⟨fun h => ?_, fun c l ec bc cl => ⟨fun h => ?_, fun pre p post e h => ?_⟩⟩⟩
    · rw [if_neg (by omega)]
      exact sized_ok a vars.length _ _ _ tn tk _ s x2 len.1 len.2
    · rw [if_pos o]
      rcases h with h | ⟨c, h, b⟩
      · rw [h]
      · rw [h]; dsimp only; rw [if_pos b]
    · rw [if_pos o, ec]
      dsimp only
      rw [if_neg (by rw [bc]; decide), hidden_ok _ _ cl _ _ (by omega), scan_in _ _ _ h]
      dsimp only
      rw [orAll_app 16 _ _ _ fun q hq => by
        obtain ⟨p, m, e⟩ := List.mem_map.1 hq
        have := h p m; rw [len.1]; omega, hide_ok _ _ fun p m => (h p m).1]
      exact sized_ok a vars.length _ _ _ tn tk _ s x2 (by unfold hide; rw [List.length_map, List.length_zipIdx]; exact len.1) len.2
    · have sc := scan_out (plusNames W vars cells free).length p post pre (plusKinds W vars cells free ++ List.replicate (vars.length + cells.length + free.length - (plusNames W vars cells free).length) 0) h
      rw [if_pos o, ec]
      dsimp only
      rw [if_neg (by rw [bc]; decide), hidden_ok _ _ cl _ _ (by omega), e]
      exact ⟨fun h => by rw [sc.1 h], fun h => by rw [sc.2 h]⟩
theorem first_nil (error : String → Prop) : FirstNegative [] error := fun pre w v post e => by cases pre <;> cases e
theorem first_cons {w : String} {v : Int} {l : List (String × Int)} {error : String → Prop} (a : v < 0 → error w) (b : 0 ≤ v → FirstNegative l error) : FirstNegative ((w, v) :: l) error := by
  intro pre w' v' post e h n
  cases pre with
  | nil => cases e; exact a n
  | cons x pre => cases e; exact b (h _ List.mem_cons_self) pre w' v' post rfl (fun y m => h y (List.mem_cons_of_mem _ m)) n
end
theorem firstBad : ∀ l : List (String × Int), ¬(∀ x ∈ l, 0 ≤ x.2) → ∃ pre w v post, l = pre ++ (w, v) :: post ∧ (∀ x ∈ pre, 0 ≤ x.2) ∧ v < 0
  | [], h => absurd (fun _ m => by cases m) h
  | (w, v) :: l, h => by
    by_cases n : v < 0
    · exact ⟨[], w, v, l, rfl, fun _ m => by (cases m), n⟩
    · obtain ⟨pre, w', v', post, e, a, b⟩ := firstBad l fun a => h fun x m => by
        rcases List.mem_cons.1 m with m | m
        · subst m; exact Int.not_lt.1 n
        · exact a x m
      exact ⟨(w, v) :: pre, w', v', post, by rw [e]; rfl, fun x m => by
        rcases List.mem_cons.1 m with m | m
        · subst m; exact Int.not_lt.1 n
        · exact a x m, b⟩
theorem law : Law fns where
  pos W file a s := pos_ok W file a s
  plain _ _ _ _ := rfl
  init W file a s names varnames en ev := by
    dsimp only [fns]
    unfold init_
    try dsimp only
    rcases W.audit (cs "code.__new__") [.obj a.code, .obj a.filename, .obj a.name, .int a.argcount, .int a.posonly, .int a.kwonly, .int a.nlocals, .int a.stacksize, .int a.flags] s with ⟨e | u, s1⟩
    · exact ⟨fun _ _ h => by cases h; rfl, fun _ h => by cases h⟩
    refine ⟨fun _ _ h => by (cases h), fun _ h => ?_⟩
    cases h; dsimp only
    refine ⟨?_, fun h => ?_⟩
    · refine first_cons (fun n => by rw [if_pos n]; rfl) fun p => ?_
      rw [if_neg (by omega)]
      refine first_cons (fun n => by rw [if_pos n]; rfl) fun p => ?_
      rw [if_neg (by omega)]
      refine first_cons (fun n => by rw [if_pos n]; rfl) fun p => ?_
      rw [if_neg (by omega)]
      refine first_cons (fun n => by rw [if_pos n]; rfl) fun p => ?_
      exact first_nil _
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), en, ev]
      simp only [Option.map_some]
      rcases W.copy names s1 with ⟨e | n', s2⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
      cases h; dsimp only
      rcases W.copy varnames s2 with ⟨e | v', s3⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
      cases h; dsimp only
      have same : ∀ t (s : St _ _), copied W t s = copyOr_ W t s := by intro t s; cases t <;> rfl
      rw [same]
      rcases copyOr_ W a.freevars s3 with ⟨e | f', s4⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
      cases h; dsimp only
      rw [same]
      rcases copyOr_ W a.cellvars s4 with ⟨e | c', s5⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      exact ⟨fun _ _ h => by (cases h), fun _ _ h => by cases h; rfl⟩
  replace W file self co c s := by
    dsimp only [fns]
    unfold replace_
    try dsimp only
    generalize c.argcount.getD co.argcount = n1
    generalize c.posonly.getD co.posonly = n2
    generalize c.kwonly.getD co.kwonly = n3
    generalize c.nlocals.getD co.nlocals = n4
    generalize c.stacksize.getD co.stacksize = n5
    generalize c.flags.getD co.flags = n6
    generalize c.firstlineno.getD co.firstlineno = n7
    refine ⟨?_, fun h => ?_⟩
    · refine first_cons (fun n => by rw [if_pos n]; rfl) fun p => ?_
      rw [if_neg (by omega)]
      refine first_cons (fun n => by rw [if_pos n]; rfl) fun p => ?_
      rw [if_neg (by omega)]
      refine first_cons (fun n => by rw [if_pos n]; rfl) fun p => ?_
      rw [if_neg (by omega)]
      refine first_cons (fun n => by rw [if_pos n]; rfl) fun p => ?_
      rw [if_neg (by omega)]
      refine first_cons (fun n => by rw [if_pos n]; rfl) fun p => ?_
      rw [if_neg (by omega)]
      refine first_cons (fun n => by rw [if_pos n]; rfl) fun p => ?_
      rw [if_neg (by omega)]
      refine first_cons (fun n => by rw [if_pos n]; rfl) fun p => ?_
      exact first_nil _
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [show codeOr_ W self c.code s = given c.code (W.getCode self s) s from by cases c.code <;> rfl]
      rcases given c.code (W.getCode self s) s with ⟨e | code, s1⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
      cases h; dsimp only
      rcases W.audit (cs "code.__new__") [.obj (some code), .obj (some (c.filename.getD co.filename)), .obj (some (c.name.getD co.name)), .int n1, .int n2, .int n3, .int n4, .int n5, .int n6] s1 with ⟨e | u, s2⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ h => by cases h⟩
      refine ⟨fun _ _ h => by (cases h), fun _ h => ?_⟩
      cases h; dsimp only
      have same : ∀ t k n (s : St _ _), namesOr_ W self t k n s = given t (W.localNames self k n s) s := fun t _ _ _ => by cases t <;> rfl
      rw [same]
      rcases given c.varnames (W.localNames self 32 co.nlocals s2) s2 with ⟨e | v', s3⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
      cases h; dsimp only
      rw [same]
      rcases given c.cellvars (W.localNames self 64 co.ncellvars s3) s3 with ⟨e | c', s4⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      refine ⟨fun _ _ h => by (cases h), fun _ _ h => ?_⟩
      cases h; dsimp only
      rw [same]
      rcases given c.freevars (W.localNames self 128 co.nfreevars s4) s4 with ⟨e | f', s5⟩
      · exact ⟨fun _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩
      exact ⟨fun _ _ h => by (cases h), fun _ _ h => by cases h; rfl⟩

/-! The laws leave one answer; for a function that calls another one, when this one is the function as it is written. -/
section
variable {F : Fns} (q : Law F) {O S : Type} [DecidableEq O] (W : World O S)
include q
theorem pos_det (file : T) (a : Args O) (s : St O S) (none_null : ∀ o, W.isTuple o = true → ∃ l : List O, s.tup o = l.map some) : F.pos W file a s = pos_ W file a s := by
  have x := q.pos W file a s; have y := law.pos W file a s
  dsimp only at x y
  by_cases t : IsTuple W a.varnames ∧ IsTuple W a.cellvars ∧ IsTuple W a.freevars
  · have it : ∀ t, IsTuple W t → ∃ l, Items W s t l := fun t ⟨o, e, b⟩ => by obtain ⟨l, h⟩ := none_null o b; exact ⟨l, o, e, b, h⟩
    obtain ⟨vars, hv⟩ := it _ t.1; obtain ⟨cells, hc⟩ := it _ t.2.1; obtain ⟨free, hf⟩ := it _ t.2.2
    have x := x.2 vars cells free hv hc hf; have y := y.2 vars cells free hv hc hf
    rcases h : W.newTuple (vars.length + cells.length + free.length) s.out with ⟨_ | tn, x1⟩
    · exact (x.1 _ h).trans (y.1 _ h).symm
    have x := x.2 _ _ h; have y := y.2 _ _ h
    rcases h : W.newBytes (vars.length + cells.length + free.length) x1 with ⟨_ | tk, x2⟩
    · exact (x.1 _ h).trans (y.1 _ h).symm
    have x := x.2 _ _ h; have y := y.2 _ _ h
    by_cases o : a.flags % 2 = 1
    · exact sized_one (x.1 o) (y.1 o)
    have o : a.flags % 2 = 0 := by omega
    have x := x.2 o; have y := y.2 o
    cases c : a.code with
    | none => exact (x.1 (.inl c)).trans (y.1 (.inl c)).symm
    | some b =>
      cases ib : W.isBytes b with
      | false => exact (x.1 (.inr ⟨b, c, ib⟩)).trans (y.1 (.inr ⟨b, c, ib⟩)).symm
      | true =>
        obtain ⟨l, cl⟩ := clears_ex W.caches (unitsOf (s.byt b)) (unitsOf (s.byt b)).length 0 0 (by omega)
        have x := x.2 b l c ib cl; have y := y.2 b l c ib cl
        by_cases all : ∀ p ∈ l, 0 ≤ p ∧ p < ((plusNames W vars cells free).length : Int)
        · exact sized_one (x.1 all) (y.1 all)
        · have split : ∀ l : List Int, ¬(∀ p ∈ l, 0 ≤ p ∧ p < ((plusNames W vars cells free).length : Int)) → ∃ pre p post, l = pre ++ p :: post ∧ (∀ p ∈ pre, 0 ≤ p ∧ p < ((plusNames W vars cells free).length : Int)) ∧ ¬(0 ≤ p ∧ p < ((plusNames W vars cells free).length : Int)) := by
            intro l; induction l with
            | nil => exact fun h => absurd (fun p m => by cases m) h
            | cons p l ih =>
              intro h
              by_cases g : 0 ≤ p ∧ p < ((plusNames W vars cells free).length : Int)
              · obtain ⟨pre, p', post, e, a, b⟩ := ih fun a => h fun r m => by
                  rcases List.mem_cons.1 m with m | m
                  · subst m; exact g
                  · exact a r m
                exact ⟨p :: pre, p', post, by rw [e]; rfl, fun r m => by
                  rcases List.mem_cons.1 m with m | m
                  · subst m; exact g
                  · exact a r m, b⟩
              · exact ⟨[], p, l, rfl, fun _ m => by (cases m), g⟩
          obtain ⟨pre, p, post, e, a, b⟩ := split l all
          have x := x.2 pre p post e a; have y := y.2 pre p post e a
          by_cases n : p < 0
          · exact (x.2 n).trans (y.2 n).symm
          · exact (x.1 (by omega)).trans (y.1 (by omega)).symm
  · exact (x.1 t).trans (y.1 t).symm
theorem plain_det (p : F.pos W = pos_ W) (file : T) (a : Args O) (s : St O S) : F.plain W file a s = plain_ W file a s := by
  rw [q.plain W file a s, p]; rfl
theorem replace_det (p : F.pos W = pos_ W) (file : T) (self : O) (co : Code O) (c : Changes O) (s : St O S) : F.replace W file self co c s = replace_ W file self co c s := by
  have x := q.replace W file self co c s; have y := law.replace W file self co c s
  dsimp only at x y
  rw [show fns.pos W = pos_ W from rfl] at y
  rw [p] at x
  show _ = fns.replace W file self co c s
  generalize fns.replace W file self co c s = r' at y ⊢
  generalize F.replace W file self co c s = r at x ⊢
  generalize c.argcount.getD co.argcount = n1 at x y
  generalize c.posonly.getD co.posonly = n2 at x y
  generalize c.kwonly.getD co.kwonly = n3 at x y
  generalize c.nlocals.getD co.nlocals = n4 at x y
  generalize c.stacksize.getD co.stacksize = n5 at x y
  generalize c.flags.getD co.flags = n6 at x y
  generalize c.firstlineno.getD co.firstlineno = n7 at x y
  by_cases h : ∀ z ∈ [("co_argcount", n1), ("co_posonlyargcount", n2), ("co_kwonlyargcount", n3), ("co_nlocals", n4), ("co_stacksize", n5), ("co_flags", n6), ("co_firstlineno", n7)], 0 ≤ z.2
  · have x := x.2 h; have y := y.2 h
    rcases h : given c.code (W.getCode self s) s with ⟨e | code, s1⟩
    · exact (x.1 _ _ h).trans (y.1 _ _ h).symm
    have x := x.2 _ _ h; have y := y.2 _ _ h
    rcases h : W.audit (cs "code.__new__") [.obj (some code), .obj (some (c.filename.getD co.filename)), .obj (some (c.name.getD co.name)), .int n1, .int n2, .int n3, .int n4, .int n5, .int n6] s1 with ⟨e | u, s2⟩
    · exact (x.1 _ _ h).trans (y.1 _ _ h).symm
    have x := x.2 _ h; have y := y.2 _ h
    rcases h : given c.varnames (W.localNames self 32 co.nlocals s2) s2 with ⟨e | v', s3⟩
    · exact (x.1 _ _ h).trans (y.1 _ _ h).symm
    have x := x.2 _ _ h; have y := y.2 _ _ h
    rcases h : given c.cellvars (W.localNames self 64 co.ncellvars s3) s3 with ⟨e | v', s4⟩
    · exact (x.1 _ _ h).trans (y.1 _ _ h).symm
    have x := x.2 _ _ h; have y := y.2 _ _ h
    rcases h : given c.freevars (W.localNames self 128 co.nfreevars s4) s4 with ⟨e | v', s5⟩
    · exact (x.1 _ _ h).trans (y.1 _ _ h).symm
    exact (x.2 _ _ h).trans (y.2 _ _ h).symm
  · obtain ⟨pre, w, v, post, e, a, b⟩ := firstBad _ h
    exact (x.1 pre w v post e a b).trans (y.1 pre w v post e a b).symm
theorem init_det (p : F.pos W = pos_ W) (file : T) (a : Args O) (s : St O S) {names varnames : O} (en : a.names = some names) (ev : a.varnames = some varnames) : F.init W file a s = init_ W file a s := by
  have x := q.init W file a s names varnames en ev; have y := law.init W file a s names varnames en ev
  dsimp only at x y
  rw [show fns.pos W = pos_ W from rfl] at y
  rw [p] at x
  show _ = fns.init W file a s
  generalize fns.init W file a s = r' at y ⊢
  generalize F.init W file a s = r at x ⊢
  rcases h : W.audit (cs "code.__new__") [.obj a.code, .obj a.filename, .obj a.name, .int a.argcount, .int a.posonly, .int a.kwonly, .int a.nlocals, .int a.stacksize, .int a.flags] s with ⟨e | u, s1⟩
  · exact (x.1 _ _ h).trans (y.1 _ _ h).symm
  have x := x.2 _ h; have y := y.2 _ h
  by_cases h : ∀ z ∈ [("argcount", a.argcount), ("posonlyargcount", a.posonly), ("kwonlyargcount", a.kwonly), ("nlocals", a.nlocals)], 0 ≤ z.2
  · have x := x.2 h; have y := y.2 h
    rcases h : W.copy names s1 with ⟨e | n', s2⟩
    · exact (x.1 _ _ h).trans (y.1 _ _ h).symm
    have x := x.2 _ _ h; have y := y.2 _ _ h
    rcases h : W.copy varnames s2 with ⟨e | n', s3⟩
    · exact (x.1 _ _ h).trans (y.1 _ _ h).symm
    have x := x.2 _ _ h; have y := y.2 _ _ h
    rcases h : copied W a.freevars s3 with ⟨e | f', s4⟩
    · exact (x.1 _ _ h).trans (y.1 _ _ h).symm
    have x := x.2 _ _ h; have y := y.2 _ _ h
    rcases h : copied W a.cellvars s4 with ⟨e | f', s5⟩
    · exact (x.1 _ _ h).trans (y.1 _ _ h).symm
    exact (x.2 _ _ h).trans (y.2 _ _ h).symm
  · obtain ⟨pre, w, v, post, e, a, b⟩ := firstBad _ h
    exact (x.1 pre w v post e a b).trans (y.1 pre w v post e a b).symm
end
end PyLean.CoreLibs.Cnw
