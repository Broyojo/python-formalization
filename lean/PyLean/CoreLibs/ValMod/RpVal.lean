import PyLean.CoreLibs.ValMod.Gw
import PyLean.CoreLibs.ValMod.Policy
import PyLean.CoreLibs.NetMod.RqHttp
import PyLean.CoreLibs.NetMod.RqProxy

/-! parse_keqv_list and proxy_bypass_environment of urllib.request on actual texts -/

namespace PyLean.CoreLibs.ValMod.Rp
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-! ### parse_keqv_list -/
abbrev Dic := List (T × T)
def setD (d : Dic) (k v : T) : Dic := d.filter (fun p => p.1 != k) ++ [(k, v)]
/-- `t.split('=', 1)` -/
def cutEq (t : T) : List V := if 61 ∈ t then [.str (t.takeWhile (· != 61)), .str ((t.dropWhile (· != 61)).drop 1)] else [.str t]
def Bkv : World Dic V := { (vW (fun _ _ => none) cmps : World Dic V) with
  call := fun n a => match n, a with
    | "{}", [] => pure (.name "parsed")
    | "_.split(_, _)", [.str t, .str [61], .int 1] => pure (.lst (cutEq t))
    | "_[_]", [.str t, .int i] => itemV (.str t) i
    | "_[_:_]", [.str t, .int 1, .int (-1)] => pure (.str (t.drop 1).dropLast)
    | "_[_] = _", [.name "parsed", .str k, .str v] => fun d => (.ok .none, setD d k v)
    | _, _ => unmodelled }
section
variable {U : Type} (W : World U V)
/-- The body of the loop -/
def kvBody (parsed : V) (_ : Unit) (elt : V) : M U V (Unit ⊕ Unit) := do
  let x4 ← W.call "_.split(_, _)" [elt, (W.s "="), (W.int 1)]
  let l5 ← unp W 2 x4
  let k' := l5.getD 0 W.none
  let v := l5.getD 1 W.none
  let r6 ← joined (α := V) (do
    let b7 ← joined (do
      let x10 ← W.call "_[_]" [v, (W.int 0)]
      let c9 ← W.test "_ == _" [x10, (W.s "\"")]
      if c9 = true then do
        let x12 ← W.call "_[_]" [v, (W.int (-1))]
        let c11 ← W.test "_ == _" [x12, (W.s "\"")]
        return c11
      else do
        return false)
    if b7 = true then do
      let x8 ← W.call "_[_:_]" [v, (W.int 1), (W.int (-1))]
      let v := x8
      return v
    else do
      return v)
  let v := r6
  do_ W "_[_] = _" [parsed, k', v]
  return (.inl ())
end
/-- The value: without the quotation marks if it has one at both ends -/
def unq (r : T) : T := if r.head? = some 34 ∧ r.getLast? = some 34 then (r.drop 1).dropLast else r
def kvOf (t : T) : Except V (T × T) :=
  if 61 ∈ t then (let r := (t.dropWhile (· != 61)).drop 1
    if r = [] then .error (bad "IndexError" "string index out of range") else .ok (t.takeWhile (· != 61), unq r))
  else .error (bad "ValueError" "not enough values to unpack (expected 2, got 1)")
def keqvF (l : List T) : Except V Dic := let r := runG (rqKeqv (gW Bkv) (l.length + 1) (.lst (l.map .str))) []; r.1.map fun _ => r.2

theorem last_item (r : T) (h : r ≠ []) (s : Dic) : (itemV (.str r) (-1) : M Dic V V) s = (.ok (.str [r.getLast h]), s) := by
  have hl : 0 < r.length := by cases r with | nil => exact absurd rfl h | cons _ _ => simp
  unfold itemV; dsimp only
  rw [if_neg (by decide), if_pos (by omega), show ((r.length : Int) + -1).toNat = r.length - 1 by omega, ← List.getLast?_eq_getElem?, List.getLast?_eq_some_getLast h]; rfl
theorem kv_run (t : T) (d : Dic) : kvBody Bkv (.name "parsed") () (.str t) d = match kvOf t with | .error e => (.error e, d) | .ok (k, v) => (.ok (.inl ()), setD d k v) := by
  have a1 : ∀ d, Bkv.call "_.split(_, _)" [.str t, Bkv.s "=", Bkv.int 1] d = (.ok (.lst (cutEq t)), d) := fun _ => rfl
  unfold kvBody kvOf joined
  rw [bind_run, a1]; dsimp only
  by_cases h : 61 ∈ t
  · rw [if_pos h]
    have a2 : ∀ d, unp Bkv 2 (.lst (cutEq t)) d = (.ok [.str (t.takeWhile (· != 61)), .str ((t.dropWhile (· != 61)).drop 1)], d) := fun _ => by unfold cutEq; rw [if_pos h]; rfl
    rw [bind_run, a2]; dsimp only
    generalize (t.dropWhile (· != 61)).drop 1 = r
    generalize t.takeWhile (· != 61) = k
    rw [show ([V.str k, V.str r] : List V).getD 0 Bkv.none = .str k from rfl, show ([V.str k, V.str r] : List V).getD 1 Bkv.none = .str r from rfl]
    cases r with
    | nil => rfl
    | cons c r =>
      rw [if_neg (by simp)]
      have b1 : ∀ d, Bkv.call "_[_]" [.str (c :: r), Bkv.int 0] d = (.ok (.str [c]), d) := fun _ => rfl
      have b2 : ∀ d, Bkv.call "_[_]" [.str (c :: r), Bkv.int (-1)] d = (.ok (.str [(c :: r).getLast (by simp)]), d) := fun _ => last_item _ _ _
      have b3 : ∀ (x : Nat) d, Bkv.test "_ == _" [.str [x], Bkv.s "\""] d = (.ok ([x] == [34]), d) := fun _ _ => rfl
      have b4 : ∀ d, Bkv.call "_[_:_]" [.str (c :: r), Bkv.int 1, Bkv.int (-1)] d = (.ok (.str ((c :: r).drop 1).dropLast), d) := fun _ => rfl
      have b5 : ∀ (v : T) d, (do do_ Bkv "_[_] = _" [.name "parsed", .str k, .str v]; return .inl () : M Dic V (Unit ⊕ Unit)) d = (.ok (.inl ()), setD d k v) := fun _ _ => rfl
      unfold unq
      rw [List.getLast?_eq_some_getLast (show c :: r ≠ [] by simp)]
      simp only [bind_run, b1, b3]
      by_cases h1 : c = 34
      · subst h1
        simp only [beq_self_eq_true, if_true, bind_run, b2, b3, pure_run]
        by_cases h2 : (34 :: r).getLast (by simp) = 34
        · simp only [h2, beq_self_eq_true, if_true, bind_run, b4, pure_run, List.head?_cons, and_self]; exact b5 _ _
        · have : ([(34 :: r).getLast (by simp)] == [34]) = false := by simpa using h2
          simp only [this, Bool.false_eq_true, if_false, pure_run, List.head?_cons, Option.some.injEq, h2, and_false]; exact b5 _ _
      · have : ([c] == [34]) = false := by simpa using h1
        simp only [this, Bool.false_eq_true, if_false, pure_run, List.head?_cons, Option.some.injEq, h1, false_and]; exact b5 _ _
  · rw [if_neg h]
    have a2 : ∀ d, unp Bkv 2 (.lst (cutEq t)) d = (.error (bad "ValueError" "not enough values to unpack (expected 2, got 1)"), d) := fun d => by
      unfold cutEq unp; rw [if_neg h, bind_run, show Bkv.items (.lst [.str t]) d = (.ok [.str t], d) from rfl]; dsimp only
      rw [if_neg (by simp), if_pos (by simp)]
      exact congrArg (fun m => ((Except.error (V.exc "ValueError" [.str (cs m)]) : Except V (List V)), d)) (show _ = "not enough values to unpack (expected 2, got 1)" by simp only [List.length_cons, List.length_nil]; decide +kernel)
    rw [bind_run, a2]
def go : List T → Dic → Except V Dic
  | [], d => .ok d
  | t :: r, d => match kvOf t with | .error e => .error e | .ok (k, v) => go r (setD d k v)
theorem list_go : ∀ (l : List T) (d : Dic), (listE (kvBody Bkv (.name "parsed")) id (l.map .str) () d).1.map (fun _ => (listE (kvBody Bkv (.name "parsed")) id (l.map .str) () d).2) = go l d
  | [], d => rfl
  | t :: l, d => by
    rw [List.map_cons, listE, go]
    simp only [bind_run, kv_run]
    cases h : kvOf t with
    | error e => rfl
    | ok p => exact list_go l _
theorem keqv_is (l : List T) : keqvF l = go l [] := by
  unfold keqvF
  have h : Sim (rqKeqv (gW Bkv) (l.length + 1) (.lst (l.map .str))) (do let _ ← listE (kvBody Bkv (.name "parsed")) id (l.map .str) (); return .name "parsed") := by
    show Sim (do let x1 ← (gW Bkv).call "{}" []; let _ ← overE (gW Bkv) (l.length + 1) (.lst (l.map .str)) () (kvBody (gW Bkv) x1) id; return x1) _
    intro a c
    rw [bind_run, show (gW Bkv).call "{}" [] ⟨a, c⟩ = (.ok (.name "parsed"), ⟨a, c⟩) from rfl]
    refine Sim.bind (sim_overE Bkv _ _ (l.map .str) rfl (by simp) () id fun b x _ => ?_) (fun _ => Sim.pure _) a c
    unfold kvBody joined unp
    sim
  rw [runG_sim h, ← list_go]
  simp only [bind_run]
  rcases listE (kvBody Bkv (.name "parsed")) id (l.map .str) () [] with ⟨_ | _, _⟩ <;> rfl

/-- `k=v`, cut at the first `=`; the value is without its quotation marks if it begins and ends with one, and a single quotation mark is an empty value. -/
def IsPair (t k v : T) : Prop := ∃ r, t = k ++ 61 :: r ∧ 61 ∉ k ∧ r ≠ [] ∧ (r = 34 :: v ++ [34] ∨ (r = [34] ∧ v = []) ∨ ((r.head? ≠ some 34 ∨ r.getLast? ≠ some 34) ∧ v = r))
def KeqvLaw (f : List T → Except V Dic) : Prop := ∀ l,
  (∀ pre t post, l = pre ++ t :: post → (∀ u ∈ pre, ∃ k v, IsPair u k v) →
    (61 ∉ t → f l = .error (bad "ValueError" "not enough values to unpack (expected 2, got 1)")) ∧
    (∀ k, 61 ∉ k → t = k ++ [61] → f l = .error (bad "IndexError" "string index out of range"))) ∧
  ((∀ u ∈ l, ∃ k v, IsPair u k v) → ∃ d, f l = .ok d ∧ (d.map Prod.fst).Nodup ∧
    ∀ k v, (k, v) ∈ d ↔ ∃ pre t post, l = pre ++ t :: post ∧ IsPair t k v ∧ ∀ u ∈ post, ∀ v', ¬IsPair u k v')

theorem cut_at (k r : T) (h : 61 ∉ k) : (k ++ 61 :: r).takeWhile (· != 61) = k ∧ ((k ++ 61 :: r).dropWhile (· != 61)).drop 1 = r := by
  have h1 : ∀ x ∈ k, (x != 61) = true := fun x hx => by simp; rintro rfl; exact h hx
  rw [List.takeWhile_append_of_pos h1, List.dropWhile_append_of_pos h1]; simp
theorem unq_iff (r v : T) (h : r ≠ []) : unq r = v ↔ (r = 34 :: v ++ [34] ∨ (r = [34] ∧ v = []) ∨ ((r.head? ≠ some 34 ∨ r.getLast? ≠ some 34) ∧ v = r)) := by
  unfold unq
  cases r with
  | nil => exact absurd rfl h
  | cons c r =>
    rcases List.eq_nil_or_concat r with rfl | ⟨m, e, rfl⟩
    · by_cases hc : c = 34
      · subst hc; simp only [List.head?_cons, List.getLast?_singleton, and_self, if_true, List.drop_one, List.tail_cons, List.dropLast_nil]
        constructor
        · rintro rfl; exact .inr (.inl (by simp))
        · rintro (h | ⟨_, rfl⟩ | ⟨h, _⟩)
          · have := congrArg List.length h; simp at this
          · rfl
          · simp at h
      · have h1 : ¬([c].head? = some 34 ∧ [c].getLast? = some 34) := by simp [hc]
        rw [if_neg h1]
        constructor
        · rintro rfl; exact .inr (.inr ⟨.inl (by simpa using hc), rfl⟩)
        · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
          · injection h with h; exact absurd h hc
          · injection h with h; exact absurd h hc
          · exact h.symm
    · rw [List.concat_eq_append]
      have hg : (c :: (m ++ [e])).getLast? = some e := List.getLast?_concat (l := c :: m)
      by_cases h1 : c = 34 ∧ e = 34
      · obtain ⟨rfl, rfl⟩ := h1
        rw [hg, if_pos ⟨rfl, rfl⟩, List.drop_one, List.tail_cons, List.dropLast_concat]
        constructor
        · rintro rfl; exact .inl rfl
        · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
          · injection h with _ h; exact List.append_cancel_right h
          · have := congrArg List.length h; simp at this
          · simp at h
      · have h2 : ¬((c :: (m ++ [e])).head? = some 34 ∧ (c :: (m ++ [e])).getLast? = some 34) := by rw [hg]; simpa using h1
        rw [if_neg h2]
        constructor
        · rintro rfl; exact .inr (.inr ⟨by rw [hg]; simp only [List.head?_cons, ne_eq, Option.some.injEq]; by_cases hc : c = 34 <;> grind, rfl⟩)
        · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
          · have h3 := congrArg List.getLast? h
            rw [hg, show 34 :: v ++ [34] = (34 :: v) ++ [34] from rfl, List.getLast?_concat] at h3
            injection h with h _; injection h3 with h3; exact absurd ⟨h, h3⟩ h1
          · have := congrArg List.length h; simp at this
          · exact h.symm
theorem cut_ex : ∀ t : T, 61 ∈ t → ∃ a b, t = a ++ 61 :: b ∧ 61 ∉ a
  | [], h => by cases h
  | c :: t, h => by
    by_cases hc : c = 61
    · exact ⟨[], t, by rw [hc]; rfl, by simp⟩
    · obtain ⟨a, b, h1, h2⟩ := cut_ex t ((List.mem_cons.1 h).resolve_left fun h => hc h.symm)
      exact ⟨c :: a, b, by rw [h1]; rfl, by simp only [List.mem_cons, not_or]; exact ⟨fun h => hc h.symm, h2⟩⟩
theorem kvOf_iff (t k v : T) : kvOf t = .ok (k, v) ↔ IsPair t k v := by
  unfold kvOf
  constructor
  · intro h
    split at h
    · rename_i hm
      dsimp only at h
      split at h
      · cases h
      · rename_i hr
        injection h with h; injection h with h1 h2
        obtain ⟨a, b, rfl, ha⟩ := cut_ex t hm
        obtain ⟨c1, c2⟩ := cut_at a b ha
        rw [c2] at hr h2; rw [c1] at h1; subst h1
        exact ⟨b, rfl, ha, hr, (unq_iff b v hr).1 h2⟩
    · cases h
  · rintro ⟨r, rfl, hk, hr, h⟩
    obtain ⟨c1, c2⟩ := cut_at k r hk
    rw [if_pos (by simp)]; dsimp only
    rw [c1, c2, if_neg hr, (unq_iff r v hr).2 h]
theorem pair_det {t k v k' v' : T} (h : IsPair t k v) (h' : IsPair t k' v') : k = k' ∧ v = v' := by
  rw [← kvOf_iff] at h h'; rw [h] at h'; injection h' with h'; injection h' with h1 h2; exact ⟨h1, h2⟩

theorem go_err (t : T) (post : List T) (e : V) (he : kvOf t = .error e) : ∀ (pre : List T) (d : Dic), (∀ u ∈ pre, ∃ k v, IsPair u k v) → go (pre ++ t :: post) d = .error e
  | [], d, _ => by rw [List.nil_append, go, he]
  | u :: pre, d, h => by
    obtain ⟨k, v, hp⟩ := h u (by simp)
    rw [List.cons_append, go, (kvOf_iff u k v).2 hp]
    exact go_err t post e he pre _ fun u hu => h u (by simp [hu])
theorem go_ok : ∀ (l : List T) (d : Dic), (∀ u ∈ l, ∃ k v, IsPair u k v) → (d.map Prod.fst).Nodup → ∃ d', go l d = .ok d' ∧ (d'.map Prod.fst).Nodup ∧
    ∀ k v, (k, v) ∈ d' ↔ (((k, v) ∈ d ∧ ∀ u ∈ l, ∀ v', ¬IsPair u k v') ∨ ∃ pre t post, l = pre ++ t :: post ∧ IsPair t k v ∧ ∀ u ∈ post, ∀ v', ¬IsPair u k v')
  | [], d, _, hd => ⟨d, rfl, hd, fun k v => ⟨fun h => .inl ⟨h, by simp⟩, fun h => by
      rcases h with h | ⟨pre, t, post, h, _⟩
      · exact h.1
      · cases pre <;> cases h⟩⟩
  | t :: l, d, h, hd => by
    obtain ⟨k0, v0, hp⟩ := h t (by simp)
    have hd2 : ((setD d k0 v0).map Prod.fst).Nodup := by
      unfold setD
      rw [List.map_append, List.nodup_append]
      refine ⟨(List.filter_sublist.map _).nodup hd, by simp, ?_⟩
      intro a ha b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      have := (List.mem_filter.1 hp).2
      simp at hb this; rw [hb]; exact this
    obtain ⟨d', h1, h2, h3⟩ := go_ok l (setD d k0 v0) (fun u hu => h u (by simp [hu])) hd2
    refine ⟨d', by rw [go, (kvOf_iff t k0 v0).2 hp]; exact h1, h2, fun k v => ?_⟩
    rw [h3]
    have hs : (k, v) ∈ setD d k0 v0 ↔ ((k, v) ∈ d ∧ k ≠ k0) ∨ (k = k0 ∧ v = v0) := by
      unfold setD; rw [List.mem_append, List.mem_filter]; simp
    rw [hs]
    constructor
    · rintro (⟨⟨h4, h5⟩ | ⟨rfl, rfl⟩, h6⟩ | ⟨pre, u, post, rfl, h4, h5⟩)
      · refine .inl ⟨h4, ?_⟩
        intro u hu v' hv
        rcases List.mem_cons.1 hu with rfl | hu
        · exact h5 (pair_det hv hp).1
        · exact h6 u hu v' hv
      · exact .inr ⟨[], t, l, rfl, hp, h6⟩
      · exact .inr ⟨t :: pre, u, post, rfl, h4, h5⟩
    · rintro (⟨h4, h5⟩ | ⟨pre, u, post, h4, h5, h6⟩)
      · refine .inl ⟨.inl ⟨h4, ?_⟩, fun u hu => h5 u (by simp [hu])⟩
        rintro rfl; exact h5 t (by simp) v0 hp
      · cases pre with
        | nil =>
          injection h4 with h4 h7; subst h4; subst h7
          obtain ⟨rfl, rfl⟩ := pair_det h5 hp
          exact .inl ⟨.inr ⟨rfl, rfl⟩, h6⟩
        | cons x pre => injection h4 with h4 h7; exact .inr ⟨pre, u, post, h7, h5, h6⟩
theorem keqvLaw_proven : KeqvLaw keqvF := by
  intro l
  refine ⟨?_, fun h => ?_⟩
  · rintro pre t post rfl hp
    rw [keqv_is]
    refine ⟨fun h => go_err t post _ (by unfold kvOf; rw [if_neg h]) pre _ hp, fun k hk ht => go_err t post _ ?_ pre _ hp⟩
    subst ht
    unfold kvOf; rw [if_pos (by simp)]; dsimp only; rw [(cut_at k [] hk).2, if_pos rfl]
  · obtain ⟨d, h1, h2, h3⟩ := go_ok l [] h (by simp)
    refine ⟨d, by rw [keqv_is, h1], h2, fun k v => ?_⟩
    rw [h3]; simp

/-- keeps the first of two equal keys -/
def kv_w1 (l : List T) : Except V Dic := keqvF l.reverse
/-- cuts at the last `=` -/
def kv_w2 (l : List T) : Except V Dic := .ok (l.foldl (fun d t => setD d (((t.reverse.dropWhile (· != 61)).drop 1).reverse) (unq (t.reverse.takeWhile (· != 61)).reverse)) [])
/-- takes a quotation mark off at each end by itself -/
def kv_w3 (l : List T) : Except V Dic := (keqvF l).map fun d => d.map fun p => (p.1, let v := if p.2.head? = some 34 then p.2.drop 1 else p.2; if v.getLast? = some 34 then v.dropLast else v)
/-- leaves the quotation marks on -/
def kv_w4 (l : List T) : Except V Dic := (go (l.map fun t => t.takeWhile (· != 61) ++ [61, 34] ++ (t.dropWhile (· != 61)).drop 1 ++ [34]) [])
def dicOf (r : Except V Dic) : Dic := match r with | .ok d => d | _ => []
theorem kv_no (f : List T → Except V Dic) (l : List T) (pre post : List T) (t k v : T) (hl : l = pre ++ t :: post) (h0 : (l.all fun u => (kvOf u).toBool) = true) (h1 : dicOf (.ok [(k, v)]) = dicOf ((kvOf t).map fun p => [p])) (h2 : (post.all fun u => match kvOf u with | .ok p => p.1 != k | _ => true) = true)
    (h : (k, v) ∉ dicOf (f l)) : ¬KeqvLaw f := by
  intro hf
  have hp : IsPair t k v := by
    rw [← kvOf_iff]
    cases hk : kvOf t with
    | error e => rw [hk] at h1; cases h1
    | ok p => rw [hk] at h1; injection h1 with h1; rw [h1]
  obtain ⟨d, h3, _, h4⟩ := (hf l).2 fun u hu => by
    have := List.all_eq_true.1 h0 u hu
    cases hk : kvOf u with
    | error e => rw [hk] at this; cases this
    | ok p => exact ⟨p.1, p.2, (kvOf_iff u p.1 p.2).1 hk⟩
  rw [h3] at h
  refine h ((h4 k v).2 ⟨pre, t, post, hl, hp, fun u hu v' hv => ?_⟩)
  have := List.all_eq_true.1 h2 u hu
  rw [(kvOf_iff u k v').2 hv] at this; simp at this
theorem kv_w1_no : ¬KeqvLaw kv_w1 := kv_no _ [cs "a=1", cs "a=2"] [cs "a=1"] [] (cs "a=2") (cs "a") (cs "2") rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem kv_w2_no : ¬KeqvLaw kv_w2 := kv_no _ [cs "a=b=c"] [] [] (cs "a=b=c") (cs "a") (cs "b=c") rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem kv_w3_no : ¬KeqvLaw kv_w3 := kv_no _ [cs "a=\"b"] [] [] (cs "a=\"b") (cs "a") (cs "\"b") rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem kv_w4_no : ¬KeqvLaw kv_w4 := kv_no _ [cs "a=\"b\""] [] [] (cs "a=\"b\"") (cs "a") (cs "b") rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The law of the body itself -/
def KeqvReal : Prop := KeqvLaw keqvF
theorem keqvReal_proven : KeqvReal := keqvLaw_proven
end PyLean.CoreLibs.ValMod.Rp
