import PyLean.CoreLibs.TypingMod.Law1

/-! The law of substitution for Lib/typing.py, second part: the arguments are prepared, the arguments of an alias are replaced, and the subscript of an alias is the substitution. -/

namespace PyLean.CoreLibs.TypingMod.Law

open PyLean.CoreLibs.Cli (PStr cs)

variable (E : Env) (σ : Sub)

theorem embs_nil {l : List Tr} (h : embs l = []) : l = [] := by cases l with | nil => rfl | cons a l => cases h

/-! ### Arguments that are taken as they are -/

theorem check_ty (msg : PStr) (t : Tr) (h : ok 1 t = true) : typeCheck E (emb t) { msg := msg } = .ok (emb t) := by
  cases t with
  | cls n =>
    rw [ok, decide_eq_true_eq] at h
    have : ∀ (a : Ob), a = .cls n → typeCheck E a { msg := msg } = .ok a := fun a e => by
      subst e; unfold typeCheck; rw [show typeConvert E (.cls n) none false none = .ok (.cls n) from rfl, okB]
      dsimp only; rw [if_neg (by simp [genOf])]; split
      · rfl
      · rw [if_neg (by simp), if_neg (by simp [isForm, generic, protocol, h.1, h.2.1])]; rfl
    exact this _ rfl
  | var n => rfl
  | star n => rfl
  | pvar n => simp [ok] at h
  | plist l => simp [ok] at h
  | al o nm i l =>
    have hg := org_gp h
    rw [emb_al]; unfold typeCheck typeConvert; cases o with
    | none => rfl
    | some n =>
      have := (ok_al h).2 n rfl
      simp [okB, genOf, isForm, orgOf, generic, protocol, this.1, this.2.1]; rfl
theorem not_star (t : Tr) (h : ok 0 t = true) : isUnpack (emb t) = false := by
  cases t with
  | star n => simp [ok] at h
  | al o nm i l => cases o <;> rfl
  | _ => rfl
theorem subst_tv (t : Tr) (h : ok 0 t = true) : typevarSubst E (emb t) = .ok (emb t) := by
  unfold typevarSubst; rw [check_ty E _ t (ok_mono t h (by omega) (by omega)), okB, not_star t h]; rfl
theorem check_all (msg : PStr) : ∀ l : List Tr, oks 1 l = true → (embs l).mapM (fun a => typeCheck E a { msg := msg }) = .ok (embs l)
  | [], _ => rfl
  | a :: l, h => by
    rw [oks, Bool.and_eq_true] at h
    rw [embs, List.mapM_cons, check_ty E msg a h.1, okB, check_all msg l h.2]; rfl
/-- What a ParamSpec may get: a list of types or a ParamSpec. -/
def isPl : Tr → Bool
  | .plist l => oks 1 l
  | .pvar _ => true
  | _ => false
theorem subst_ps (t : Tr) (h : isPl t = true) : paramspecSubst E (emb t) = .ok (emb t) := by
  cases t with
  | plist l => show (do pure (Ob.tup (← (embs l).mapM _)) : R Ob) = _; rw [check_all E _ l h]; rfl
  | pvar n => rfl
  | _ => cases h
theorem isPl_ok (t : Tr) (h : isPl t = true) : ok 3 t = true := by cases t <;> first | rfl | cases h | simpa [ok, isPl] using h
theorem noTuple (t : Tr) (h : ok 3 t = true) : unpackedArgs (emb t) = .ok none := by
  cases t with
  | al o nm i l => cases o <;> rfl
  | _ => rfl
theorem noConv (t : Tr) : typeConvert E (emb t) none false none = .ok (emb t) := by
  cases t with
  | al o nm i l => cases o <;> rfl
  | _ => rfl

/-! ### The arguments of a subscript, and what they are after `__typing_prepare_subst__` -/

/-- The list for a ParamSpec may be written as a list or as a tuple. -/
def plOb (c : Bool) : Tr → Ob
  | .plist l => if c then .lst (embs l) else .tup (embs l)
  | t => emb t
/-- The arguments that a type parameter gets in the subscript. -/
def rawOf (c : Bool) : Ob → List Ob
  | .tv n => [emb (σ.tv n)]
  | .ps n => [plOb c (σ.ps n)]
  | .tvt n => embs (σ.ts n)
  | _ => []
/-- Its one argument after the preparation. -/
def finOf (c : Bool) : Ob → Ob
  | .tv n => emb (σ.tv n)
  | .ps n => emb (σ.ps n)
  | .tvt n => if c then .lst (embs (σ.ts n)) else .tup (embs (σ.ts n))
  | a => a
/-- A TypeVar gets a type; a ParamSpec a list of types or a ParamSpec; a TypeVarTuple any number of types, but some if it has a default. -/
def Fits (p : Ob) : Prop := match p with
  | .tv n => ok 0 (σ.tv n) = true
  | .ps n => isPl (σ.ps n) = true
  | .tvt n => oks 1 (σ.ts n) = true ∧ (E.dflt n = none ∨ σ.ts n ≠ [])
  | _ => False
theorem isParam_pl (c : Bool) (t : Tr) (h : isPl t = true) : isParamExpr (plOb c t) = true := by
  cases t with
  | plist l => cases c <;> rfl
  | pvar n => rfl
  | _ => cases h
theorem anyLen_raw (c : Bool) (p : Ob) (h : Fits E σ p) : ∀ a ∈ rawOf σ c p, anyLen a = .ok none ∧ unpackedArgs a = .ok none ∧ typeConvert E a none false none = .ok a := by
  have key : ∀ t, ok 3 t = true → anyLen (emb t) = .ok none ∧ unpackedArgs (emb t) = .ok none ∧ typeConvert E (emb t) none false none = .ok (emb t) := fun t ht => by
    refine ⟨?_, noTuple t ht, noConv E t⟩; unfold anyLen; rw [noTuple t ht]; rfl
  intro a ha
  cases p with
  | tv n => rw [List.mem_singleton.1 ha]; exact key _ (ok_mono _ h (by omega) (by omega))
  | ps n =>
    rw [List.mem_singleton.1 ha]
    cases hp : σ.ps n with
    | plist l => cases c <;> exact ⟨rfl, rfl, rfl⟩
    | pvar n => exact key _ rfl
    | _ => simp only [Fits, hp] at h; cases h
  | tvt n =>
    rw [rawOf, embs_map] at ha; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact key t (ok_mono t ((oks_iff _ _).1 h.1 t ht) (by omega) (by omega))
  | _ => cases h
theorem findAny_none : ∀ (l : List Ob) (k : Nat), (∀ a ∈ l, anyLen a = .ok none) → findAny none k l = .ok none
  | [], _, _ => rfl
  | a :: l, k, h => by rw [findAny, h a (.head _)]; exact findAny_none l (k + 1) fun b hb => h b (.tail _ hb)
theorem idx_mid (p q : List Ob) (s : Ob) (h : s ∉ p) : (p ++ s :: q).idxOf s = p.length := idx_split p q s h
theorem getMid {α : Type} (A B : List α) (x : α) : (A ++ x :: B)[A.length]? = some x := by simp
theorem raw_len (c : Bool) : ∀ q : List Ob, (∀ p ∈ q, Fits E σ p) → (∀ p ∈ q, isTvt p = false) → (q.flatMap (rawOf σ c)).length = q.length
  | [], _, _ => rfl
  | p :: q, h, h2 => by
    rw [List.flatMap_cons, List.length_append, raw_len c q (fun a ha => h a (.tail _ ha)) fun a ha => h2 a (.tail _ ha), List.length_cons]
    have h3 := h p (.head _); have h4 := h2 p (.head _)
    cases p with
    | tv n | ps n => simp only [rawOf, List.length_singleton]; omega
    | tvt n => cases h4
    | _ => cases h3
theorem fin_same (c c' : Bool) (p : Ob) (h : isTvt p = false) : finOf σ c p = finOf σ c' p := by cases p <;> first | rfl | cases h
/-- A list for a ParamSpec becomes a tuple. -/
def tupled : Ob → Ob
  | .lst l => .tup l
  | a => a
theorem psStep (nm : R PStr) (p q A B : List Ob) (y : Ob) (n : Nat) (b : Bool) (h : Ob.ps n ∉ p) (hA : A.length = p.length) (hy : isParamExpr y = true) :
    ∃ b', paramspecPrepare E nm (p ++ .ps n :: q) (.ps n) ⟨b, A ++ y :: B⟩ = .ok ⟨b', A ++ tupled y :: B⟩ := by
  unfold paramspecPrepare; rw [if_neg (by simp), idx_mid p q _ h]
  have h1 : ¬ p.length = (A ++ y :: B).length := by simp [hA]
  have h3 : (A ++ y :: B)[p.length]? = some y := by rw [← hA]; exact getMid _ _ _
  have h4 : ∃ a l, A ++ y :: B = a :: l ∧ ((p ++ Ob.ps n :: q).length = 1 → a = y) := by
    cases A with
    | nil => exact ⟨_, _, rfl, fun _ => rfl⟩
    | cons a l => exact ⟨a, _, rfl, fun h => by simp at h hA; omega⟩
  obtain ⟨a, l, h4, h5⟩ := h4
  have key : ∃ b', (match (Args.mk b (A ++ y :: B)).l[p.length]?, (Args.mk b (A ++ y :: B)).l with
    | some x, a :: _ =>
      if (p ++ Ob.ps n :: q).length = 1 ∧ ¬ isParamExpr a then pure ⟨false, [(Args.mk b (A ++ y :: B)).ob]⟩
      else match x with
        | .lst l => pure ⟨false, (Args.mk b (A ++ y :: B)).l.take p.length ++ [.tup l] ++ (Args.mk b (A ++ y :: B)).l.drop (p.length + 1)⟩
        | _ => pure (Args.mk b (A ++ y :: B))
    | _, _ => (do tErr (cs "Too few arguments for " ++ (← nm)) : R Args) : R Args) = .ok ⟨b', A ++ tupled y :: B⟩ := by
    dsimp only; rw [h3, h4]; dsimp only
    rw [if_neg (fun h => h.2 (by rw [h5 h.1]; exact hy)), ← h4]
    cases y with
    | lst l => refine ⟨false, ?_⟩; rw [← hA]; simp; rfl
    | _ => exact ⟨b, rfl⟩
  cases E.dflt (paramId (Ob.ps n)) with
  | none => exact key
  | some d => dsimp only; rw [if_neg h1]; exact key
theorem tvtStep (nm : R PStr) (p q A M B : List Ob) (n : Nat) (b : Bool) (h : Ob.tvt n ∉ p) (hq : ∀ y ∈ q, isTvt y = false) (hA : A.length = p.length) (hB : B.length = q.length)
    (hall : ∀ a ∈ A ++ (M ++ B), anyLen a = .ok none) (hd : E.dflt n = none ∨ M ≠ []) :
    tvtPrepare E nm (p ++ .tvt n :: q) (.tvt n) ⟨b, A ++ (M ++ B)⟩ = .ok ⟨false, A ++ Args.ob ⟨b, M⟩ :: B⟩ := by
  have e1 : (A ++ (M ++ B)).length - q.length = A.length + M.length := by simp only [List.length_append, hB]; omega
  have e2 : (p ++ Ob.tvt n :: q).length - p.length - 1 = q.length := by simp only [List.length_append, List.length_cons]; omega
  have e3 : ((A ++ (M ++ B)).take (A.length + M.length)).drop A.length = M := by rw [← List.append_assoc, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), List.drop_left]
  have e4 : (A ++ (M ++ B)).drop (A.length + M.length) = B := by rw [← List.append_assoc, ← List.length_append, List.drop_left]
  unfold tvtPrepare
  rw [if_neg (by simp), idx_mid p q _ h]; dsimp only
  rw [if_neg (by
    rw [Bool.not_eq_true, List.any_eq_false]; intro y hy
    have : y ∈ q := by rw [show p ++ Ob.tvt n :: q = (p ++ [Ob.tvt n]) ++ q by simp, show p.length + 1 = (p ++ [Ob.tvt n]).length by simp, List.drop_left] at hy; exact hy
    rw [hq y this]; decide), findAny_none _ 0 hall, okB]; dsimp only
  rw [e2, if_neg (by simp [hB]; omega)]
  simp only [pure_bind]
  rw [e1, ← hA, e3, e4, List.take_left, Nat.sub_self]
  have e6 : (p ++ Ob.tvt n :: q).length - q.length - A.length - A.length - 1 = 0 := by simp [hA]; omega
  rw [e6]
  cases hd' : E.dflt (paramId (Ob.tvt n)) with
  | none => simp [okB]; rfl
  | some d =>
    have : M ≠ [] := hd.resolve_left (by rw [show n = paramId (Ob.tvt n) from rfl, hd']; simp)
    dsimp only; rw [if_neg (by have := List.length_pos_iff.2 this; omega)]; simp [okB]; rfl
/-- `__typing_prepare_subst__` of the parameters `q`, after those of `p`: each one gets its one argument. -/
theorem prep (nm : R PStr) (c : Bool) : ∀ (q p A : List Ob) (b : Bool), (p ++ q).Nodup → (∀ x ∈ q, Fits E σ x) → (∀ x ∈ q, ∀ y ∈ q, isTvt x = true → isTvt y = true → x = y) → A.length = p.length → (∀ a ∈ A, anyLen a = .ok none ∨ ∀ y ∈ q, isTvt y = false) →
    ∃ c' b', q.foldlM (fun (args : Args) x => match x with
      | .tv _ => typevarPrepare E nm (p ++ q) x args
      | .ps _ => paramspecPrepare E nm (p ++ q) x args
      | .tvt _ => tvtPrepare E nm (p ++ q) x args
      | _ => pure args) ⟨b, A ++ q.flatMap (rawOf σ c)⟩ = .ok ⟨b', A ++ q.map (finOf σ c')⟩
  | [], p, A, b, _, _, _, _, _ => ⟨c, b, by simp; rfl⟩
  | x :: q, p, A, b, hn, hf, hu, hA, ha => by
    have hx : x ∉ p := fun h => (List.nodup_append.1 hn).2.2 x h x (.head _) rfl
    have hxq : x ∉ q := (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1
    have hfx := hf x (.head _)
    have hq : isTvt x = true → ∀ y ∈ q, isTvt y = false := fun ht y hy => by
      cases h : isTvt y with
      | false => rfl
      | true => have := hu x (.head _) y (.tail _ hy) ht h; subst this; exact absurd hy hxq
    have e : p ++ x :: q = (p ++ [x]) ++ q := by simp
    have done : ∀ (y : Ob) (b1 : Bool) (m : R Args), m = .ok ⟨b1, A ++ y :: q.flatMap (rawOf σ c)⟩ → (isTvt x = false → anyLen y = .ok none ∧ ∀ c', y = finOf σ c' x) → (isTvt x = true → ∃ c', y = finOf σ c' x) →
        ∃ c' b', (m >>= fun s => q.foldlM (fun (args : Args) z => match z with
          | .tv _ => typevarPrepare E nm (p ++ x :: q) z args
          | .ps _ => paramspecPrepare E nm (p ++ x :: q) z args
          | .tvt _ => tvtPrepare E nm (p ++ x :: q) z args
          | _ => pure args) s) = .ok ⟨b', A ++ (x :: q).map (finOf σ c')⟩ := fun y b1 m hm h1 h2 => by
      have h3 := prep nm c q (p ++ [x]) (A ++ [y]) b1 (e ▸ hn) (fun z hz => hf z (.tail _ hz)) (fun y hy z hz => hu y (.tail _ hy) z (.tail _ hz)) (by simp [hA]) (fun a h => by
        cases ht : isTvt x with
        | true => exact .inr (hq ht)
        | false =>
          rcases List.mem_append.1 h with h | h
          · exact (ha a h).imp id fun k z hz => k z (.tail _ hz)
          · rw [List.mem_singleton.1 h]; exact .inl (h1 ht).1)
      obtain ⟨c1, b2, h3⟩ := h3
      rw [← e, List.append_assoc, List.append_assoc] at h3
      cases ht : isTvt x with
      | false => exact ⟨c1, b2, by rw [hm, okB, List.map_cons, ← (h1 ht).2 c1]; exact h3⟩
      | true =>
        obtain ⟨c2, h4⟩ := h2 ht
        refine ⟨c2, b2, ?_⟩
        rw [hm, okB, List.map_cons, ← h4, ← List.map_congr_left fun z hz => fin_same σ c1 c2 z (hq ht z hz)]; exact h3
    rw [List.foldlM_cons]
    have hlen : A ++ (x :: q).flatMap (rawOf σ c) = A ++ (rawOf σ c x ++ q.flatMap (rawOf σ c)) := by simp
    rw [hlen]
    cases x with
    | tv n =>
      refine done (emb (σ.tv n)) b _ ?_ (fun _ => ⟨(anyLen_raw E σ c (.tv n) hfx _ (.head _)).1, fun _ => rfl⟩) (fun h => by cases h)
      dsimp only; unfold typevarPrepare; rw [idx_mid p q _ hx, if_pos (by simp [rawOf, hA])]; rfl
    | ps n =>
      obtain ⟨b', h⟩ := psStep E nm p q A (q.flatMap (rawOf σ c)) (plOb c (σ.ps n)) n b hx hA (isParam_pl c _ hfx)
      have hy : tupled (plOb c (σ.ps n)) = emb (σ.ps n) := by
        cases hp : σ.ps n with
        | plist l => cases c <;> rfl
        | pvar n => rfl
        | _ => simp only [Fits, hp] at hfx; cases hfx
      rw [hy] at h
      refine done (emb (σ.ps n)) b' _ h (fun _ => ⟨?_, fun _ => rfl⟩) (fun h => by cases h)
      have := noTuple _ (isPl_ok _ hfx); unfold anyLen; rw [this]; rfl
    | tvt n =>
      refine done (Args.ob ⟨b, embs (σ.ts n)⟩) false _ ?_ (fun h => by cases h) (fun _ => ⟨b, by cases b <;> rfl⟩)
      refine tvtStep E nm p q A _ _ n b hx (hq rfl) hA (raw_len E σ c q (fun y hy => hf y (.tail _ hy)) (hq rfl)) (fun a h => ?_) (hfx.2.imp id fun h k => h (embs_nil k))
      rcases List.mem_append.1 h with h | h
      · exact (ha a h).resolve_right fun k => by have := k _ (.head _); cases this
      · rcases List.mem_append.1 h with h | h
        · exact (anyLen_raw E σ c (.tvt n) hfx a h).1
        · obtain ⟨z, hz, h⟩ := List.mem_flatMap.1 h; exact (anyLen_raw E σ c z (hf z (.tail _ hz)) a h).1
    | _ => cases hfx
end PyLean.CoreLibs.TypingMod.Law
