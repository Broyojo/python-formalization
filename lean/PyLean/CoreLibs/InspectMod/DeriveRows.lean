import PyLean.CoreLibs.InspectMod.Derive

/-! What the functions of Derive.lean do: the signature of a function that `def` makes, the `FullArgSpec` of a signature, and the signature of a bound method. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

section
variable {ω U β : Type}

/-! ### Parameters in order -/

theorem fine_of (ps : List (Param U)) (h1 : ps.Pairwise fun p q => p.kind.num ≤ q.kind.num ∧ (p.kind = q.kind → p.kind ≠ .varPos ∧ p.kind ≠ .varKw)) (h2 : (ps.map (·.name)).Nodup)
    (h3 : ps.Pairwise fun p q => plain p → p.dflt ≠ none → plain q → q.dflt ≠ none) : Fine ps := by
  rintro pre p post rfl
  have a1 := fun q hq => (List.pairwise_append.1 h1).2.2 q hq p (by simp)
  have a3 := fun q hq => (List.pairwise_append.1 h3).2.2 q hq p (by simp)
  rw [List.map_append, List.nodup_append] at h2
  unfold broken
  rw [if_neg, if_neg, if_neg, if_neg]
  · exact fun h => h2.2.2 p.name h p.name (by simp) rfl
  · rintro ⟨x, y, q, hq, z, w⟩; exact a3 q hq z w x y
  · rintro ⟨q, hq, h⟩; have := (a1 q hq).1; omega
  · rintro ⟨x, q, hq, h⟩
    have := (a1 q hq).2 h
    rw [h] at this; exact x.elim this.1 this.2
theorem broken_none {pre : List (Param U)} {p : Param U} : broken pre p = none ↔ ¬((p.kind = .varPos ∨ p.kind = .varKw) ∧ ∃ q ∈ pre, q.kind = p.kind) ∧ (¬ ∃ q ∈ pre, p.kind.num < q.kind.num) ∧
    (¬(plain p ∧ p.dflt = none ∧ ∃ q ∈ pre, plain q ∧ q.dflt ≠ none)) ∧ p.name ∉ pre.map (·.name) := by
  unfold broken
  constructor
  · intro h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
  · rintro ⟨a, b, c, d⟩; rw [if_neg a, if_neg b, if_neg c, if_neg d]
/-- Without the first parameter no rule is broken. -/
theorem fine_tail {p : Param U} {ps : List (Param U)} (h : Fine (p :: ps)) : Fine ps := by
  rintro pre q post rfl
  obtain ⟨a, b, c, d⟩ := broken_none.1 (h (p :: pre) q post rfl)
  refine broken_none.2 ⟨fun ⟨x, r, hr, y⟩ => a ⟨x, r, List.mem_cons_of_mem _ hr, y⟩, fun ⟨r, hr, y⟩ => b ⟨r, List.mem_cons_of_mem _ hr, y⟩, fun ⟨x, y, r, hr, z⟩ => c ⟨x, y, r, List.mem_cons_of_mem _ hr, z⟩, fun h => d ?_⟩
  rw [List.map_cons]; exact List.mem_cons_of_mem _ h
theorem build_fine {ps : List (Param U)} (h : Fine ps) : build none ps .posOnly false [] [] = .ok ps := ((build_iff ps none _).1 (.inr ⟨h, by simp, fun _ => rfl⟩)).symm
theorem byName_nodup (ps : List (Param U)) (h : (ps.map (·.name)).Nodup) : byNameD ps = ps := by
  unfold byNameD
  have : ∀ (l : List (Param U)) (d : List (PStr × Param U)), (l.map (·.name)).Nodup → (∀ n ∈ l.map (·.name), n ∉ d.map (·.1)) → l.foldl (fun d p => put p.name p d) d = d ++ l.map fun p => (p.name, p) := by
    intro l
    induction l with
    | nil => intro d _ _; simp
    | cons p l ih =>
      intro d h h'
      simp only [List.map_cons, List.nodup_cons] at h
      rw [List.foldl_cons, put_new (h' p.name (by simp)), ih _ h.2 fun n hn => by
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
        exact ⟨h' n (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ hn), fun e => h.1 (e ▸ hn)⟩]
      simp
  rw [this ps [] h (by simp)]; simp [Function.comp_def]
theorem sInit_fine (ps : List (Param U)) (a : Option U) (v : Bool) (h : Fine ps) (hn : (ps.map (·.name)).Nodup) : (sInit (some ⟨ps, none⟩, a, v) {} : Out (Exc U) (SigS U) Unit) = (.ok (), ⟨some ps, some a⟩) := by
  unfold sInit
  cases v
  · dsimp only; rw [if_neg (by simp), byName_nodup ps hn]
  · dsimp only; rw [if_pos rfl, build_fine h]

/-! ### The signature of a function -/

/-- A function as `def f(po, /, pk, *va, kwo, **vk)` makes it, with the other local variables `rest`. The defaults belong to the last positional parameters. -/
structure Src (U : Type) where
  po : List PStr
  pk : List PStr
  va : Option PStr
  kwo : List PStr
  vk : Option PStr
  rest : List PStr
  defaults : List U
  kwdefaults : List (PStr × U)
  anns : List (PStr × U)
def Src.fn (s : Src U) : Fun U :=
  ⟨⟨s.po ++ s.pk ++ s.kwo ++ s.va.toList ++ s.vk.toList ++ s.rest, s.po.length + s.pk.length, s.kwo.length, s.va.isSome, s.vk.isSome⟩, s.po.length, s.defaults, s.kwdefaults, s.anns⟩
/-- A name that `def` takes. -/
def Name (n : PStr) : Prop := isIdent n = true ∧ isKeyword n = false
def Src.names (s : Src U) : List PStr := s.po ++ s.pk ++ s.va.toList ++ s.kwo ++ s.vk.toList
structure Src.Good (s : Src U) : Prop where
  names : s.names.Nodup
  each : ∀ n ∈ s.names, Name n
  dflt : s.defaults.length ≤ (s.po ++ s.pk).length
/-- `some` for the last names, one for each default. -/
def lastOnes (n : Nat) (d : List U) : List (Option U) := List.replicate (n - d.length) none ++ d.map some
def Src.mk1 (s : Src U) (k : Kind) (x : PStr × Option U) : Param U := { name := x.1, kind := k, dflt := x.2, ann := s.anns.lookup x.1 }
/-- The parameters as they are written. -/
def Src.params (s : Src U) : List (Param U) :=
  let pos := (s.po ++ s.pk).zip (lastOnes (s.po ++ s.pk).length s.defaults)
  (pos.take s.po.length).map (s.mk1 .posOnly) ++ (pos.drop s.po.length).map (s.mk1 .posKw) ++ s.va.toList.map (fun n => s.mk1 .varPos (n, none)) ++ s.kwo.map (fun n => s.mk1 .kwOnly (n, s.kwdefaults.lookup n)) ++
    s.vk.toList.map fun n => s.mk1 .varKw (n, none)
def IsFromFunction (f : Fun U → Bool → Except (Exc U) (Sig U)) : Prop := ∀ s : Src U, s.Good → ∀ duck, f s.fn duck = .ok ⟨s.params, s.anns.lookup (cs "return")⟩

theorem newP_good (k : Kind) (n : PStr) (d a : Option U) (hn : Name n) (hd : k = .varPos ∨ k = .varKw → d = none) : newP k n d a = .ok { name := n, kind := k, dflt := d, ann := a } := by
  unfold newP
  rw [if_neg (fun h => h.1 (hd h.2))]
  obtain ⟨h1, h2⟩ := hn
  have : (checkName k n : Except (Exc U) _) = .ok (k, n) := by
    unfold checkName
    cases n with
    | nil => rw [ident_nil] at h1; simp at h1
    | cons c r =>
      have hc : c ≠ 46 := fun e => by rw [e, ident_dot] at h1; simp at h1
      dsimp only
      rw [if_neg (fun h => hc h.1), if_neg (fun h => by have : c :: r = 46 :: cs "format" := h; simp at this; exact hc this.1)]
      unfold checkName.valid
      rw [if_neg (by simp [h1, h2])]
  rw [this]
theorem seqE_ok {A B : Type} (f : A → Except (Exc U) B) (g : A → B) : ∀ l : List A, (∀ x ∈ l, f x = .ok (g x)) → seqE f l = .ok (l.map g)
  | [], _ => rfl
  | a :: l, h => by unfold seqE; rw [h a (by simp), seqE_ok f g l fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl
theorem posLoop_eq (anns : List (PStr × U)) : ∀ (l : List (PStr × Option U)) (n : Nat), posLoop anns l n =
    (l.take n).map (fun x => (Kind.posOnly, x.1, x.2, anns.lookup x.1)) ++ (l.drop n).map fun x => (Kind.posKw, x.1, x.2, anns.lookup x.1)
  | [], n => by simp [posLoop]
  | (a, d) :: l, 0 => by unfold posLoop; rw [if_neg (by simp), if_neg (by simp), posLoop_eq anns l 0]; simp
  | (a, d) :: l, n + 1 => by unfold posLoop; rw [if_pos (by simp), if_pos (by simp), Nat.add_sub_cancel, posLoop_eq anns l n]; simp
theorem lastOnes_zip (l : List PStr) (d : List U) (h : d.length ≤ l.length) :
    (l.take (l.length - d.length)).map (fun n => (n, (none : Option U))) ++ ((l.drop (l.length - d.length)).zip d).map (fun x => (x.1, some x.2)) = l.zip (lastOnes l.length d) := by
  unfold lastOnes
  conv => rhs; rw [← List.take_append_drop (l.length - d.length) l]
  rw [List.zip_append (by simp)]
  congr 1
  · have : ∀ a : List PStr, a.map (fun n => (n, (none : Option U))) = a.zip (List.replicate a.length none) := fun a => by induction a with | nil => rfl | cons x a ih => simp [List.replicate_succ, ih]
    rw [this]; congr 2; simp
  · rw [List.zip_map_right]; rfl
theorem mem_zip1 {A B : Type} {x : A × B} {l : List A} {m : List B} (h : x ∈ l.zip m) : x.1 ∈ l := (List.of_mem_zip h).1
theorem fromFunction_is : IsFromFunction (U := U) fromFunction := by
  intro s hg duck
  obtain ⟨hn, he, hd⟩ := hg
  have hpl : s.fn.code.nargs = (s.po ++ s.pk).length := by simp [Src.fn]
  have t1 : s.fn.code.names.take s.fn.code.nargs = s.po ++ s.pk := by
    rw [hpl]
    have : s.fn.code.names = (s.po ++ s.pk) ++ (s.kwo ++ (s.va.toList ++ s.vk.toList ++ s.rest)) := by simp [Src.fn]
    rw [this, List.take_left]
  have t2 : (s.fn.code.names.drop s.fn.code.nargs).take s.fn.code.nkw = s.kwo := by
    rw [hpl]
    have : s.fn.code.names = (s.po ++ s.pk) ++ (s.kwo ++ (s.va.toList ++ s.vk.toList ++ s.rest)) := by simp [Src.fn]
    rw [this, List.drop_left]; simp [Src.fn]
  have hplan : plan s.fn = .ok (s.params.map fun p => (p.kind, p.name, p.dflt, p.ann)) := by
    unfold plan
    dsimp only
    rw [t1, t2]
    have e0 : cutAt s.fn.code.nargs s.fn.defaults.length (s.po ++ s.pk).length = (s.po ++ s.pk).length - s.defaults.length := by
      unfold cutAt; rw [show s.fn.defaults.length = s.defaults.length from rfl, hpl, if_pos hd]
    rw [e0, show s.fn.defaults = s.defaults from rfl, lastOnes_zip _ _ hd, posLoop_eq]
    have nm : s.fn.code.names = (s.po ++ s.pk ++ s.kwo) ++ (s.va.toList ++ (s.vk.toList ++ s.rest)) := by simp [Src.fn]
    have ln : s.fn.code.nargs + s.fn.code.nkw = (s.po ++ s.pk ++ s.kwo).length := by simp [Src.fn]; omega
    have i1 : (if s.fn.code.varargs then (index s.fn.code.names (s.fn.code.nargs + s.fn.code.nkw)).map some else .ok none : Except (Exc U) (Option PStr)) = .ok s.va := by
      show (if s.va.isSome then _ else _) = _
      rw [ln, nm]
      cases s.va with
      | none => rfl
      | some v => simp [index, Except.map]
    have i2 : (if s.fn.code.varkw then (index s.fn.code.names (if s.fn.code.varargs then s.fn.code.nargs + s.fn.code.nkw + 1 else s.fn.code.nargs + s.fn.code.nkw)).map some else .ok none : Except (Exc U) (Option PStr)) = .ok s.vk := by
      show (if s.vk.isSome then (index _ (if s.va.isSome then _ else _)).map some else _) = _
      rw [ln, nm]
      cases s.vk with
      | none => rfl
      | some v =>
        cases s.va with
        | none => simp [index, Except.map]
        | some w =>
          have := at_ (s.po ++ s.pk ++ s.kwo ++ [w]) v s.rest ((s.po ++ s.pk ++ s.kwo).length + 1) (by simp; omega)
          have e : s.po ++ s.pk ++ s.kwo ++ ((some w).toList ++ ((some v).toList ++ s.rest)) = s.po ++ s.pk ++ s.kwo ++ [w] ++ v :: s.rest := by simp
          rw [e]; simp only [Option.isSome_some, if_true, index]; rw [this]; rfl
    rw [i1, i2]
    dsimp only
    unfold Src.params Src.mk1
    simp only [List.map_append, List.map_map, Function.comp_def]
    cases s.va <;> cases s.vk <;> rfl
  have pn : s.params.map (·.name) = s.names := by
    unfold Src.params Src.names Src.mk1
    simp only [List.map_append, List.map_map, Function.comp_def]
    rw [← List.map_append, List.take_append_drop]
    have : ((s.po ++ s.pk).zip (lastOnes (s.po ++ s.pk).length s.defaults)).map (fun x => x.1) = s.po ++ s.pk := by
      rw [zip_names, List.take_of_length_le]; unfold lastOnes; simp at hd ⊢; omega
    rw [this]; simp
  have pv : ∀ p ∈ s.params, p.kind = .varPos ∨ p.kind = .varKw → p.dflt = none := by
    unfold Src.params Src.mk1
    intro p hp
    simp only [List.mem_append, List.mem_map] at hp
    rcases hp with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp
  have hseq : seqE (fun x => newP x.1 x.2.1 x.2.2.1 x.2.2.2) (s.params.map fun p => (p.kind, p.name, p.dflt, p.ann)) = .ok s.params := by
    have := seqE_ok (fun x : Kind × PStr × Option U × Option U => newP x.1 x.2.1 x.2.2.1 x.2.2.2) (fun x => ({ name := x.2.1, kind := x.1, dflt := x.2.2.1, ann := x.2.2.2 } : Param U)) (s.params.map fun p => (p.kind, p.name, p.dflt, p.ann)) fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact newP_good _ _ _ _ (he _ (by rw [← pn]; exact List.mem_map.2 ⟨p, hp, rfl⟩)) (pv p hp)
    rw [this, List.map_map]
    congr 1
    conv => rhs; rw [← List.map_id s.params]
    refine List.map_congr_left fun p hp => ?_
    have : p.id = 0 := by
      unfold Src.params Src.mk1 at hp
      simp only [List.mem_append, List.mem_map] at hp
      rcases hp with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
    cases p; simp at this; subst this; rfl
  have hfine : Fine s.params := by
    refine fine_of _ ?_ (by rw [pn]; exact hn) ?_
    · unfold Src.params Src.mk1
      have one : ∀ (k : Kind) (l : List PStr) (f : PStr → Param U), k ≠ .varPos ∧ k ≠ .varKw ∨ l.length ≤ 1 → (∀ n, (f n).kind = k) → (l.map f).Pairwise fun p q => p.kind.num ≤ q.kind.num ∧ (p.kind = q.kind → p.kind ≠ .varPos ∧ p.kind ≠ .varKw) := by
        intro k l f h hf
        rw [List.pairwise_map]
        rcases h with h | h
        · exact List.Pairwise.imp (fun _ => by simp only [hf]; exact ⟨Nat.le_refl _, fun _ => h⟩) (List.pairwise_of_forall (R := fun _ _ => True) fun _ _ => trivial)
        · match l, h with
          | [], _ => simp
          | [x], _ => simp
      have two : ∀ (k : Kind) (l : List (PStr × Option U)) (f : PStr × Option U → Param U), k ≠ .varPos ∧ k ≠ .varKw → (∀ n, (f n).kind = k) → (l.map f).Pairwise fun p q => p.kind.num ≤ q.kind.num ∧ (p.kind = q.kind → p.kind ≠ .varPos ∧ p.kind ≠ .varKw) := by
        intro k l f h hf
        rw [List.pairwise_map]
        exact List.Pairwise.imp (fun _ => by simp only [hf]; exact ⟨Nat.le_refl _, fun _ => h⟩) (List.pairwise_of_forall (R := fun _ _ => True) fun _ _ => trivial)
      refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨two .posOnly _ _ (by simp) (fun _ => rfl), two .posKw _ _ (by simp) (fun _ => rfl), ?_⟩,
        one .varPos _ _ (.inr (by cases s.va <;> simp)) (fun _ => rfl), ?_⟩, one .kwOnly _ _ (.inl (by simp)) (fun _ => rfl), ?_⟩, one .varKw _ _ (.inr (by cases s.vk <;> simp)) (fun _ => rfl), ?_⟩ <;> intro p hp q hq <;> simp only [List.mem_append, List.mem_map] at hp hq <;> obtain ⟨_, _, rfl⟩ := hq
      · obtain ⟨_, _, rfl⟩ := hp; simp [Kind.num]
      · rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Kind.num]
      · rcases hp with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp [Kind.num]
      · rcases hp with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp [Kind.num]
    · have key : ((s.po ++ s.pk).zip (lastOnes (s.po ++ s.pk).length s.defaults)).Pairwise fun a b => a.2 ≠ none → b.2 ≠ none := by
        have : (((s.po ++ s.pk).zip (lastOnes (s.po ++ s.pk).length s.defaults)).map (·.2)).Pairwise fun a b => a ≠ none → b ≠ none := by
          rw [List.map_snd_zip (by unfold lastOnes; simp at hd ⊢; omega)]
          unfold lastOnes
          refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
          · rw [List.pairwise_replicate]; right; simp
          · rw [List.pairwise_map]; exact List.pairwise_of_forall fun _ _ => by simp
          · intro a ha b _ h; exact absurd (List.eq_of_mem_replicate ha) h
        rwa [List.pairwise_map] at this
      have cut : ∀ (l : List (PStr × Option U)) (n : Nat), l.Pairwise (fun a b => a.2 ≠ none → b.2 ≠ none) → ((l.take n).map (s.mk1 .posOnly) ++ (l.drop n).map (s.mk1 .posKw)).Pairwise fun p q => plain p → p.dflt ≠ none → plain q → q.dflt ≠ none := by
        intro l n h
        rw [← List.take_append_drop n l] at h
        obtain ⟨a, b, c⟩ := List.pairwise_append.1 h
        refine List.pairwise_append.2 ⟨List.pairwise_map.2 (a.imp fun h _ x _ => h x), List.pairwise_map.2 (b.imp fun h _ x _ => h x), fun p hp q hq => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
        exact fun _ h _ => c x hx y hy h
      unfold Src.params
      have np : ∀ (l : List PStr) (f : PStr → Param U), (∀ n, ¬ plain (f n)) → (l.map f).Pairwise fun p q => plain p → p.dflt ≠ none → plain q → q.dflt ≠ none := fun l f h =>
        List.pairwise_map.2 (List.pairwise_of_forall fun a _ => fun h' => absurd h' (h a))
      refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨cut _ _ key, np _ _ (by simp [plain, Src.mk1]), ?_⟩, np _ _ (by simp [plain, Src.mk1]), ?_⟩, np _ _ (by simp [plain, Src.mk1]), ?_⟩ <;>
      · intro p _ q hq _ _ h
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq
        simp [plain, Src.mk1] at h
  unfold fromFunction
  rw [hplan]
  dsimp only
  rw [hseq]
  dsimp only
  rw [sInit_fine _ _ _ hfine (by rw [pn]; exact hn)]
  rfl

/-! ### `getfullargspec` -/

def ofKind (k : Kind) (ps : List (Param U)) : List (Param U) := ps.filter fun p => p.kind = k
def dflts (ps : List (Param U)) : List (PStr × U) := ps.filterMap fun p => p.dflt.map fun d => (p.name, d)
/-- Each field from the parameters: the positional-only ones come first, and an annotation of the result is the first one. -/
def fullSpec (s : Sig U) : Full U :=
  let of := fun k => ofKind k s.params
  { args := (of .posOnly).map (·.name) ++ (of .posKw).map (·.name)
    varargs := (of .varPos).getLast?.map (·.name)
    varkw := (of .varKw).getLast?.map (·.name)
    defaults := (dflts (s.params.filter fun p => plain p)).map (·.2)
    kwonly := (of .kwOnly).map (·.name)
    kwdefaults := dflts (of .kwOnly)
    anns := (s.ret.map fun r => (cs "return", r)).toList ++ s.params.filterMap fun p => p.ann.map fun a => (p.name, a) }
theorem getLast_cons {A B : Type} (f : A → B) (a : A) (l : List A) (o : Option B) : ((a :: l).getLast?.map f).or o = (l.getLast?.map f).or (some (f a)) := by
  cases l with
  | nil => rfl
  | cons b l => rw [List.getLast?_cons_cons]; cases h : (b :: l).getLast? with
    | none => simp at h
    | some x => rfl
theorem fold_full : ∀ (ps : List (Param U)) (a : FAcc U), (ps.map (·.name)).Nodup → (∀ n ∈ ps.map (·.name), n ∉ a.kwdefaults.map (·.1) ∧ n ∉ a.anns.map (·.1)) →
    ps.foldl fullStep a = ⟨a.posonly ++ (ofKind .posOnly ps).map (·.name), a.args ++ (ofKind .posKw ps).map (·.name), ((ofKind .varPos ps).getLast?.map (·.name)).or a.varargs,
      ((ofKind .varKw ps).getLast?.map (·.name)).or a.varkw, a.defaults ++ (dflts (ps.filter fun p => plain p)).map (·.2), a.kwonly ++ (ofKind .kwOnly ps).map (·.name),
      a.kwdefaults ++ dflts (ofKind .kwOnly ps), a.anns ++ ps.filterMap fun p => p.ann.map fun x => (p.name, x)⟩
  | [], a, _, _ => by simp [ofKind, dflts]
  | p :: ps, a, hn, hd => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨d1, d2⟩ := hd p.name (by simp)
    have hr : ∀ n ∈ ps.map (·.name), n ∉ a.kwdefaults.map (·.1) ∧ n ∉ a.anns.map (·.1) ∧ n ≠ p.name := fun n h =>
      ⟨(hd n (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ h)).1, (hd n (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ h)).2, fun e => hn.1 (e ▸ h)⟩
    rw [List.foldl_cons, fold_full ps _ hn.2 (by
      intro n h
      obtain ⟨x, y, z⟩ := hr n h
      unfold fullStep
      cases hk : p.kind <;> cases hf : p.dflt <;> cases ha : p.ann <;> simp [put_new d1, put_new d2, x, y, z] <;> simp_all)]
    unfold fullStep ofKind dflts
    cases hk : p.kind <;> cases hf : p.dflt <;> cases ha : p.ann <;> simp [put_new d1, put_new d2, hk, hf, ha, plain, getLast_cons]
/-- For a signature whose names differ, and are not `return`, which is a keyword. -/
def IsFull (f : Sig U → Full U) : Prop := ∀ s : Sig U, (s.params.map (·.name)).Nodup → cs "return" ∉ s.params.map (·.name) → f s = fullSpec s
theorem fullOf_is : IsFull (U := U) fullOf := fun s h1 h2 => by
  unfold fullOf fullSpec
  rw [fold_full s.params _ h1 fun n h => ⟨by simp, by cases s.ret with
    | none => simp
    | some r => simp; exact fun e => h2 (e ▸ h)⟩]
  simp
/-- Any `Exception` of `_signature_from_callable` becomes a TypeError; the others pass. -/
def FullArgIs (isException : Exc U → Bool) (sig : M ω U (Sig U)) (_ : Unit) (s : ω) (R : Out (Exc U) ω β) (k : Full U → ω → Prop) : Prop :=
  Tries (sig s) (fun g s => k (fullOf g) s) fun e s => R = (.error (if isException e then .py "TypeError" (cs "unsupported callable") else e), s)
theorem fullArgE (isException : Exc U → Bool) (sig : M ω U (Sig U)) : Only (FullArgIs isException sig) (fun _ => fullArgSpec isException sig) := only fun _ s R k => by
  unfold FullArgIs fullArgSpec
  rw [then_bind, then_try]
  simp only [then_pure]
  refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
  cases isException e <;> simp [then_err]

/-! ### `_signature_bound_method` -/

/-- For a signature that the constructor lets pass: without a parameter, or with a keyword-only one or `**kwargs` first, a ValueError; `*args` first takes the object, and nothing changes; else the first parameter is gone. -/
def IsBound (f : Sig U → Except (Exc U) (Sig U)) : Prop := ∀ s : Sig U, Fine s.params → f s = match s.params with
  | [] => .error (.py "ValueError" (cs "invalid method signature"))
  | p :: ps => match p.kind with
    | .kwOnly | .varKw => .error (.py "ValueError" (cs "invalid method signature"))
    | .varPos => .ok s
    | _ => .ok ⟨ps, s.ret⟩
theorem boundMethod_is : IsBound (U := U) boundMethod := fun s h => by
  obtain ⟨ps, r⟩ := s
  unfold boundMethod withParams
  cases ps with
  | nil => rfl
  | cons p ps =>
    dsimp only at h ⊢
    rw [build_fine h, build_fine (fine_tail h)]
    cases hk : p.kind <;> simp [Except.map]
/-- The object is the first argument: the bound signature takes the call, and gives the same values, if no keyword has the name of the first parameter. -/
theorem bound_call (part : Bool) (p : Param U) (ps : List (Param U)) (v : U) (as : List U) (kw : List (PStr × U)) (hk : plain p) (hn : has p.name kw = false) :
    call part (p :: ps) (v :: as) kw = (call part ps as kw).map ((p.name, .given (.one v)) :: ·) := by
  have hx : extra (p :: ps) kw = extra ps kw := by
    unfold extra
    refine List.filter_congr fun x hx => ?_
    have : x.1 ≠ p.name := fun e => by
      have : (kw.lookup p.name).isSome = false := hn
      rw [← e] at this
      have h2 : ∀ l : List (PStr × U), x ∈ l → (l.lookup x.1).isSome = true := by
        intro l; induction l with
        | nil => simp
        | cons y l ih => intro h; rw [List.lookup_cons]; by_cases e : x.1 == y.1
                         · simp [e]
                         · simp only [e]; exact ih ((List.mem_cons.1 h).resolve_left fun e' => e (by simp [e']))
      rw [h2 kw hx] at this; simp at this
    unfold reach
    rw [List.filter_cons]
    split <;> simp [this]
  have ha : ((p :: ps).all fun p => p.kind ≠ .varKw) = ps.all fun p => p.kind ≠ .varKw := by
    rw [List.all_cons]; rcases hk with h | h <;> simp [h]
  unfold call
  rw [hx, ha]
  by_cases c : extra ps kw ≠ [] ∧ (ps.all fun p => p.kind ≠ .varKw) = true
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c]
    conv => lhs; unfold slots
    rcases hk with h | h <;> simp [h, hn]
end
end PyLean.CoreLibs.InspectMod
