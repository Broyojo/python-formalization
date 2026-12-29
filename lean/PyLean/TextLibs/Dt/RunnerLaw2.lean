import PyLean.TextLibs.Dt.RunnerLaw

/-! The laws of DocTestRunner: __record_outcome, merge, __patched_linecache_getlines, run and summarize -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### __record_outcome and merge -/
/-- v is a dict whose keys are texts, each of them once. -/
def IsDict {β : Type} (v : V) (s : S) (y : R β) (K : Names → Prop) : Prop := (∀ l, namesOf v = some l → (l.map (·.1)).Nodup → K l) ∧ ((¬∃ l, namesOf v = some l ∧ (l.map (·.1)).Nodup) → y = (.error badShape, s))
theorem isDict_iff {β : Type} {v} {s : S} {y : R β} {K} {k : Names → S → R β} {w} (h : ∀ l, (l.map (·.1)).Nodup → (K l ↔ y = k l s)) : IsDict v s y K ↔ y = Then (dictM v w s) k := by
  unfold IsDict dictM
  cases hv : namesOf v with
  | none => simp [raise_run, then_error]
  | some l =>
    simp only [ite_run, then_ite, pure_run, then_ok, raise_run, then_error]
    by_cases hn : (l.map (·.1)).Nodup
    · rw [if_pos hn]; exact ⟨fun k => (h l hn).1 (k.1 l rfl hn), fun k => ⟨fun _ q _ => (by cases q; exact (h l hn).2 k), fun q => absurd ⟨l, rfl, hn⟩ q⟩⟩
    · rw [if_neg hn]; exact ⟨fun k => k.2 fun ⟨_, q, q2⟩ => (by cases q; exact hn q2), fun k => ⟨fun _ q q2 => (by cases q; exact absurd q2 hn), fun _ => k⟩⟩
/-- new is d with v for the key n, at its place, or at the end. -/
def SetIn (d : Names) (n : T) (v : V) (new : Names) : Prop := (n ∈ d.map (·.1) → new.map (·.1) = d.map (·.1)) ∧ (n ∉ d.map (·.1) → new.map (·.1) = d.map (·.1) ++ [n]) ∧ new.lookup n = some v ∧ ∀ k, k ≠ n → new.lookup k = d.lookup k
theorem set_nodup {d : Names} (h : (d.map (·.1)).Nodup) (n v) : ((setOption d n v).map (·.1)).Nodup := by
  rw [set_keys]; split
  · exact h
  · rename_i q; exact List.nodup_append.2 ⟨h, by simp, fun a ha b hb e => q (by simp at hb; rw [← hb, ← e]; exact ha)⟩
theorem lookup_same (k : T) : ∀ d : Names, d.lookup k = @List.lookup T V instBEqOfDecidableEq k d
  | [] => rfl
  | (n, v) :: d => by
    unfold List.lookup
    by_cases h : k = n
    · subst h; rw [show (k == k) = true from beq_self_eq_true k, show (@BEq.beq T instBEqOfDecidableEq k k) = true from decide_eq_true rfl]
    · rw [show (k == n) = false from beq_false_of_ne h, show (@BEq.beq T instBEqOfDecidableEq k n) = false from decide_eq_false h]; exact lookup_same k d
theorem setIn_iff {d : Names} (h : (d.map (·.1)).Nodup) (n v) (new : Names) : SetIn d n v new ↔ new = setOption d n v := by
  have hk := set_keys d n v; have hl : ∀ q, (setOption d n v).lookup q = if q = n then some v else d.lookup q := fun q => by rw [lookup_same, lookup_same]; exact set_lookup d n v q
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine (same_dict _ _ ?_ (set_nodup h n v) fun k => ?_).symm
    · rw [hk]; split
      · rename_i q; exact (h1 q).symm
      · rename_i q; exact (h2 q).symm
    · rw [← lookup_same, ← lookup_same, hl]; split
      · rename_i q; rw [q, h3]
      · rename_i q; exact (h4 k q).symm
  · rintro rfl
    exact ⟨fun q => by rw [hk, if_pos q], fun q => by rw [hk, if_neg q], by rw [hl, if_pos rfl], fun k q => by rw [hl, if_neg q]⟩
/-- a and b are three ints each; K gets the three sums. -/
def AddAt {β : Type} (a b : V) (s : S) (y : R β) (K : V → Prop) : Prop := IsTriple a s y fun f t k => IsTriple b s y fun f2 t2 k2 => IsNumber f s y fun f => IsNumber t s y fun t => IsNumber k s y fun k =>
  IsNumber f2 s y fun f2 => IsNumber t2 s y fun t2 => IsNumber k2 s y fun k2 => K (V.list [.int (f + f2), .int (t + t2), .int (k + k2)])
theorem add_iff {β : Type} {a b} {s : S} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : AddAt a b s y K ↔ y = Then (add3 a b w s) k := by
  unfold add3; simp only [bind_run, then_then, pure_run, then_ok]
  exact isTriple_iff fun _ _ _ => isTriple_iff fun _ _ _ => isNumber_iff fun _ => isNumber_iff fun _ => isNumber_iff fun _ => isNumber_iff fun _ => isNumber_iff fun _ => isNumber_iff fun _ => h _
/-- The dict old gets the contents new, when self still has it. -/
def Stored (old new : Names) (s : S) (K : S → Prop) : Prop := (s.attrs (cs "self._stats") = some (dictV old) → K (s.put [(cs "self._stats", dictV new)])) ∧ (¬s.attrs (cs "self._stats") = some (dictV old) → K s)
theorem stored_iff {old new s w} {y : R V} {K} {k : S → R V} (h : ∀ s, K s ↔ y = k s) : Stored old new s K ↔ y = Then (putStats old new w s) fun _ s => k s := by
  unfold Stored putStats; simp only [then_ok]
  by_cases q : s.attrs (cs "self._stats") = some (dictV old)
  · rw [if_pos q]; exact ⟨fun l => (h _).1 (l.1 q), fun l => ⟨fun _ => (h _).2 l, fun n => absurd q n⟩⟩
  · rw [if_neg q]; exact ⟨fun l => (h _).1 (l.2 q), fun l => ⟨fun n => absurd n q, fun _ => (h _).2 l⟩⟩
/-- self.n goes up by i. -/
def Up (n : String) (i : Int) (s : S) (y : R V) (K : S → Prop) : Prop := Mine s n y fun v => IsNumber v s y fun v => K (s.put [(cs n, .int (v + i))])
theorem up_iff {n i s w} {y : R V} {K} {k : S → R V} (h : ∀ s, K s ↔ y = k s) : Up n i s y K ↔ y = Then (addTo n i w s) fun _ s => k s := by
  unfold addTo; simp only [bind_run, then_then, set_run, then_ok]; exact mine_iff fun _ => isNumber_iff fun _ => h _
theorem old_iff {α : Type} {o : Option α} {d : α} {P : α → Prop} : (∃ u, (∀ v, o = some v → u = v) ∧ (o = none → u = d) ∧ P u) ↔ P (o.getD d) := by cases o <;> simp
/-- The three numbers are added to those that the test's name has, or to zeros, and to the three totals. -/
def RecordAt (test : V) (failures tries skips : Int) (w : World) (s : S) (y : R V) : Prop := Mine s "self._stats" y fun d => IsDict d s y fun d => Read test "name" w s y fun n s => IsText n s y fun n =>
  ∃ u, (∀ v, d.lookup n = some v → u = v) ∧ (d.lookup n = none → u = V.list [.int 0, .int 0, .int 0]) ∧ AddAt (V.list [.int failures, .int tries, .int skips]) u s y fun v =>
    Mine s "self._stats" y fun d => IsDict d s y fun d => Read test "name" w s y fun n s => IsText n s y fun n => ∀ new, SetIn d n v new → Stored d new s fun s =>
      Up "self.failures" failures s y fun s => Up "self.tries" tries s y fun s => Up "self.skips" skips s y fun s => y = (.ok .none, s)
theorem record_iff {a f t k w s y} : RecordAt a f t k w s y ↔ y = recordOutcome a f t k w s := by
  unfold RecordAt recordOutcome; simp only [old_iff, bind_run]
  exact mine_iff fun _ => isDict_iff fun _ _ => read_iff fun _ _ => isText_iff fun _ => add_iff fun _ => mine_iff fun _ => isDict_iff fun _ hd => read_iff fun _ _ => isText_iff fun _ =>
    (the_iff (setIn_iff hd _ _)).trans (stored_iff fun _ => up_iff fun _ => up_iff fun _ => up_iff fun _ => Iff.rfl)
/-- Each entry of other, in its order, is added to the one of the same name, or put at the end. -/
def MergeAll (s : S) (y : R V) (K : Names → Prop) : Names → Names → Prop
  | [], d => K d
  | (n, v) :: l, d => (∀ u, d.lookup n = some u → AddAt v u s y fun v => ∀ new, SetIn d n v new → MergeAll s y K l new) ∧
    (d.lookup n = none → IsTriple v s y fun a b c => ∀ new, SetIn d n (V.list [a, b, c]) new → MergeAll s y K l new)
theorem mergeAll_iff {s : S} {y : R V} {K} {k : Names → S → R V} {w} (h : ∀ d, K d ↔ y = k d s) : ∀ l d : Names, (d.map (·.1)).Nodup → (MergeAll s y K l d ↔ y = Then (mergeLoop l d w s) k)
  | [], d, _ => h d
  | (n, v) :: l, d, hd => by
    have ih : ∀ v : V, (∀ new, SetIn d n v new → MergeAll s y K l new) ↔ y = Then (mergeLoop l (setOption d n v) w s) k := fun v => (the_iff (setIn_iff hd n v)).trans (mergeAll_iff h l _ (set_nodup hd n v))
    unfold MergeAll mergeLoop; simp only [bind_run, then_then]
    cases hl : d.lookup n with
    | none =>
      simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies, sumWith, bind_run, then_then, pure_run, then_ok]
      exact isTriple_iff fun _ _ _ => ih _
    | some u =>
      simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, sumWith]
      exact add_iff fun _ => ih _
def MergeAt (other : V) (w : World) (s : S) (y : R V) : Prop := Mine s "self._stats" y fun d => IsDict d s y fun d => Read other "_stats" w s y fun l s => IsDict l s y fun l =>
  MergeAll s y (fun new => Stored d new s fun s => y = (.ok .none, s)) l d
theorem merge_iff {o w s y} : MergeAt o w s y ↔ y = merge o w s := by
  unfold merge; simp only [bind_run]
  exact mine_iff fun _ => isDict_iff fun _ hd => read_iff fun _ _ => isDict_iff fun _ _ => mergeAll_iff (K := fun new => Stored _ new _ fun s => y = (.ok .none, s)) (k := fun new s => Then (putStats _ new w s) fun _ s => (.ok .none, s)) (fun _ => stored_iff fun _ => Iff.rfl) _ _ hd

/-! ### __patched_linecache_getlines -/
/-- t is <doctest name[d]>, with one line end behind it or none; name is no empty text and has no line end, d has decimal digits. -/
def ExampleFile (t name d : T) : Prop := ∃ e, t = cs "<doctest " ++ (name ++ (91 :: (d ++ (cs "]>" ++ e)))) ∧ (e = [] ∨ e = [10]) ∧ name ≠ [] ∧ 10 ∉ name ∧ d ≠ [] ∧ ∀ c ∈ d, UnicodeObj.isDecimalDigit c = true
def NumOf : T → Nat | [] => 0 | c :: r => (UnicodeObj.toDecimalDigit c).toNat * 10 ^ r.length + NumOf r
theorem numOf_eq (d : T) : digitsVal d = NumOf d := by
  have : ∀ (d : T) (a : Nat), d.foldl (fun a c => 10 * a + (UnicodeObj.toDecimalDigit c).toNat) a = a * 10 ^ d.length + NumOf d := fun d => by
    induction d with
    | nil => intro a; simp [NumOf]
    | cons c d ih => intro a; rw [List.foldl_cons, ih, show NumOf (c :: d) = (UnicodeObj.toDecimalDigit c).toNat * 10 ^ d.length + NumOf d from rfl, List.length_cons, Nat.pow_succ, Nat.add_mul, Nat.add_assoc, Nat.mul_comm 10 a, Nat.mul_assoc, Nat.mul_comm 10]
  unfold digitsVal; rw [this]; simp
theorem digitsEnd_eq (a d : T) (hd : ∀ c ∈ d, UnicodeObj.isDecimalDigit c = true) : digitsEnd (a ++ (91 :: d)) = d := by
  unfold digitsEnd
  rw [List.reverse_append, List.reverse_cons, List.append_assoc]
  rw [(Pdb.takeWhile_stop (p := UnicodeObj.isDecimalDigit) (w := d.reverse) (r := [91] ++ a.reverse) (fun c hc => hd c (List.mem_reverse.1 hc)) fun c hc => by cases hc; decide +kernel).1, List.reverse_reverse]
theorem exampleName_iff (t name d : T) : exampleName t = some (name, d) ↔ ExampleFile t name d := by
  constructor
  · intro h; unfold exampleName at h; simp only at h
    generalize ht : (if t.getLast? = some 10 then t.dropLast else t) = u at h
    have htu : ∃ e, t = u ++ e ∧ (e = [] ∨ e = [10]) := by
      by_cases q : t.getLast? = some 10
      · obtain ⟨a, rfl⟩ := List.getLast?_eq_some_iff.1 q; rw [if_pos q, List.dropLast_concat] at ht; exact ⟨[10], by rw [ht], .inr rfl⟩
      · rw [if_neg q] at ht; exact ⟨[], by rw [ht]; simp, .inl rfl⟩
    obtain ⟨e, rfl, he⟩ := htu
    split at h
    · rename_i hp
      rw [Bool.and_eq_true, List.isPrefixOf_iff_prefix, List.isSuffixOf_iff_suffix] at hp
      obtain ⟨⟨r, hr⟩, ⟨q, hq⟩⟩ := hp
      split at h
      · rename_i hc; obtain ⟨h1, h2, h3, h4⟩ := hc
        cases h
        generalize hb : (u.drop 9).take (u.length - 11) = b at *
        have hub : u = cs "<doctest " ++ (b ++ cs "]>") := by
          have hbne : b ≠ [] := fun z => by rw [z] at h1; exact h1 rfl
          have hlen : 11 < u.length := by
            rcases Nat.lt_or_ge 11 u.length with z | z
            · exact z
            · exfalso; apply hbne; rw [← hb, Nat.sub_eq_zero_of_le z]; rfl
          have e1 : u.drop 9 = r := by rw [← hr]; exact List.drop_left (l₁ := cs "<doctest ")
          have e2 : u.drop (u.length - 2) = cs "]>" := by
            have : q.length = u.length - 2 := by rw [← hq]; simp; rfl
            rw [← this, ← hq, List.drop_left]
          have e3 : (u.drop 9).drop (u.length - 11) = cs "]>" := by rw [List.drop_drop, show 9 + (u.length - 11) = u.length - 2 by omega, e2]
          rw [← hb]; conv => lhs; rw [← hr, ← e1, ← List.take_append_drop (u.length - 11) (u.drop 9), e3]
        have hbd : b = b.take (b.length - (digitsEnd b).length) ++ digitsEnd b := by
          have : digitsEnd b <:+ b := by unfold digitsEnd; conv => rhs; rw [← List.reverse_reverse b]
                                         exact List.reverse_suffix.2 (List.takeWhile_prefix _)
          obtain ⟨z, hz⟩ := this
          generalize digitsEnd b = dd at hz
          subst hz
          rw [List.take_left' (l₁ := z) (l₂ := dd) (by simp)]
        obtain ⟨a, ha⟩ := List.getLast?_eq_some_iff.1 h2
        rw [ha, List.dropLast_concat] at h3 h4 ⊢
        refine ⟨e, ?_, he, h3, h4, h1, fun c hc => ?_⟩
        · conv => lhs; rw [hub, hbd, ha]
          simp
        · unfold digitsEnd at hc; exact while_all c (List.mem_reverse.1 hc)
      · cases h
    · cases h
  · rintro ⟨e, rfl, he, h1, h2, h3, h4⟩
    have ht : (if (cs "<doctest " ++ (name ++ (91 :: (d ++ (cs "]>" ++ e))))).getLast? = some 10 then (cs "<doctest " ++ (name ++ (91 :: (d ++ (cs "]>" ++ e))))).dropLast else cs "<doctest " ++ (name ++ (91 :: (d ++ (cs "]>" ++ e))))) = cs "<doctest " ++ ((name ++ (91 :: d)) ++ cs "]>") := by
      rcases he with rfl | rfl
      · rw [show cs "<doctest " ++ (name ++ (91 :: (d ++ (cs "]>" ++ [])))) = (cs "<doctest " ++ (name ++ (91 :: (d ++ [93])))) ++ [62] by simp [show cs "]>" = [93, 62] from rfl]]
        rw [List.getLast?_concat, if_neg (by decide)]; simp [show cs "]>" = [93, 62] from rfl]
      · rw [show cs "<doctest " ++ (name ++ (91 :: (d ++ (cs "]>" ++ [10])))) = (cs "<doctest " ++ (name ++ (91 :: (d ++ cs "]>")))) ++ [10] by simp]
        rw [List.getLast?_concat, if_pos rfl, List.dropLast_concat]; simp
    unfold exampleName; simp only [ht]
    have hl : (cs "<doctest " ++ ((name ++ (91 :: d)) ++ cs "]>")).length - 11 = (name ++ (91 :: d)).length := by
      simp only [List.length_append, show (cs "<doctest ").length = 9 from rfl, show (cs "]>").length = 2 from rfl]; omega
    rw [if_pos (by rw [Bool.and_eq_true, List.isPrefixOf_iff_prefix, List.isSuffixOf_iff_suffix]; exact ⟨⟨_, rfl⟩, ⟨cs "<doctest " ++ (name ++ (91 :: d)), by simp⟩⟩), hl,
      show (cs "<doctest " ++ ((name ++ (91 :: d)) ++ cs "]>")).drop 9 = (name ++ (91 :: d)) ++ cs "]>" from List.drop_left (l₁ := cs "<doctest "), List.take_left, digitsEnd_eq name d h4]
    have hn : (name ++ (91 :: d)).take ((name ++ (91 :: d)).length - d.length) = name ++ [91] := by
      rw [show name ++ (91 :: d) = (name ++ [91]) ++ d by simp]; exact List.take_left' (by simp; omega)
    rw [hn, List.getLast?_concat, List.dropLast_concat, if_pos ⟨h3, rfl, h1, h2⟩]
/-- For the name of an example of this test the lines of its source; the original function, with both arguments, for another -/
def PatchedAt (filename : T) (globs : V) (w : World) (s : S) (y : R V) : Prop :=
  let Other := fun (s : S) => Mine s "self.save_linecache_getlines" y fun f => y = ap w f [.str filename, globs] s
  (∀ name d, ExampleFile filename name d → Mine s "self.test" y fun t => Read t "name" w s y fun n s => (n = .str name → Mine s "self.test" y fun t => Read t "examples" w s y fun l s => IsList l s y fun l =>
      (d.length > 4300 → y = (.error (tooMany d.length), s)) ∧ (¬d.length > 4300 → (∀ e, l[NumOf d]? = some e → Read e "source" w s y fun t s => IsText t s y fun t => y = (.ok (linesV t), s)) ∧
        (l[NumOf d]? = none → y = (.error (builtinX "IndexError" ["LookupError"] (cs (if NumOf d < 2 ^ 63 then "list index out of range" else "cannot fit 'int' into an index-sized integer"))), s)))) ∧
    (¬n = .str name → Other s)) ∧ ((¬∃ name d, ExampleFile filename name d) → Other s)
theorem patched_iff {f g w s y} : PatchedAt f g w s y ↔ y = patchedGetlines f g w s := by
  have other : ∀ s, (Mine s "self.save_linecache_getlines" y fun h => y = ap w h [.str f, g] s) ↔ y = (do callV (← rn "self.save_linecache_getlines") [.str f, g] : M V) w s := fun s => by
    rw [bind_run]; exact mine_iff fun _ => Iff.rfl
  unfold PatchedAt patchedGetlines; simp only [← exampleName_iff, other]
  cases h : exampleName f with
  | none => simp
  | some p =>
    obtain ⟨n, d⟩ := p
    have e : ∀ P : T → T → Prop, (∀ a b, some (n, d) = some (a, b) → P a b) ↔ P n d := fun P => ⟨fun q => q n d rfl, fun q a b r => by cases r; exact q⟩
    rw [e]
    refine Iff.trans ⟨fun k => k.1, fun k => ⟨k, fun q => absurd ⟨n, d, rfl⟩ q⟩⟩ ?_
    simp only [bind_run, ite_run, numOf_eq]
    refine mine_iff fun _ => read_iff fun _ _ => if_iff (mine_iff fun _ => read_iff fun _ _ => isList_iff fun l => if_iff Iff.rfl ?_) Iff.rfl
    cases l[NumOf d]? with
    | none => simp [raise_run]
    | some x =>
      simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]
      exact read_iff fun _ _ => isText_iff fun _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt
