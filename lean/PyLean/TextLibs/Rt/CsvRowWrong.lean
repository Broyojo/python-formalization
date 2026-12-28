import PyLean.TextLibs.Rt.CsvRow
/-! Wrong versions of `_dict_to_list` that differ in a result on actual values. -/
namespace PyLean.TextLibs.Rt.CsvRow
open PyLean PyLean.CoreLibs.Functools.Eff PyLean.TextLibs.Csv.Obj PyLean.TextLibs.Csv.Obj.Real

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def prN (n : Nat) : String := if n = 1 then "a" else if n = 2 then "b" else "c"
def oN : KOps Nat := ⟨fun a b => a == b, fun _ => none, fun _ => none, fun k => .ok (prN k), fun _ => none, id⟩
def stN (raises : Bool) (names : List Nat) (d : List (Nat × Nat)) : S Nat := { names := some names, restkey := 8, restval := 9, raises, d := d.map fun p => (p.1, .el p.2) }
/-- The items, as numbers -/
def pullN (g : EM (S Nat) (Option (V Nat))) : Nat → S Nat → List Nat
  | 0, _ => []
  | n + 1, s => match g s with
    | (.ok (some (.el k)), s) => k :: pullN g n s
    | (.ok (some _), _) => [77]
    | _ => []
theorem pullN_is {g : EM (S Nat) (Option (V Nat))} : ∀ (l : List Nat) (n : Nat) (s : S Nat), l.length < n → Yields g (l.map .el) s → pullN g n s = l
  | [], n + 1, s, _, ⟨s', h⟩ => by simp [pullN, h]
  | k :: l, n + 1, s, hn, ⟨s', h, r⟩ => by
    simp only [pullN, h, cellV]; rw [pullN_is l n s' (by simpa using hn) r]
def msg (r : Py (V Nat) × S Nat) : String := match r.1 with | .error (.valueError t) => t | .error _ => "raised" | .ok _ => "ok"

theorem oN_ok (l : List Nat) : ∀ n ∈ l, oN.hashS n = none ∧ oN.hashD n = none := fun _ _ => ⟨rfl, rfl⟩
/-- A key too many with 'raise'; the same with 'ignore', and a name that the dict has not, in the order of the names -/
theorem dr_at {f : {K : Type} → KOps K → Nat → V K → V K → EM (S K) (V K)} {g : {K : Type} → KOps K → V K → V K → V K → EM (S K) (Option (V K))} (h : DictRowLaw f g) : ∃ N, ∀ fuel ≥ N,
    msg (f oN fuel .self .dict (stN true [1] [(1, 5), (2, 6)])) = "dict contains fields not in fieldnames: b" ∧
    msg (f oN fuel .self .dict (stN false [1] [(1, 5), (2, 6)])) = "ok" ∧
    msg (f oN fuel .self .dict (stN true [3, 2, 1] [(1, 5), (2, 6)])) = "ok" ∧
    pullN (g oN .self .dict .it) 5 (f oN fuel .self .dict (stN true [3, 2, 1] [(1, 5), (2, 6)])).2 = [9, 6, 5] := by
  obtain ⟨N1, a⟩ := h Nat oN (stN true [1] [(1, 5), (2, 6)]) [1] prN rfl (oN_ok _) (fun _ => rfl) (fun l => .refl l)
  obtain ⟨N2, b⟩ := h Nat oN (stN false [1] [(1, 5), (2, 6)]) [1] prN rfl (oN_ok _) (fun _ => rfl) (fun l => .refl l)
  obtain ⟨N3, c⟩ := h Nat oN (stN true [3, 2, 1] [(1, 5), (2, 6)]) [3, 2, 1] prN rfl (oN_ok _) (fun _ => rfl) (fun l => .refl l)
  refine ⟨N1 + N2 + N3, fun fuel hf => ?_⟩
  obtain ⟨bad, it, m, nd, e⟩ := (a fuel (by omega)).1 ⟨rfl, 2, ⟨.el 6, by simp [stN]⟩, by decide⟩
  obtain ⟨_, _, e2, _⟩ := (b fuel (by omega)).2 (fun h => by simp [stN] at h)
  obtain ⟨s', vs, e3, r, y⟩ := (c fuel (by omega)).2 (by
    rintro ⟨_, k, ⟨c, hc⟩, hn⟩
    simp only [stN, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact absurd hn (by decide))
  dsimp only at e e2 e3 y
  have eb : bad = [2] := by
    have only : ∀ k ∈ bad, k = 2 := fun k hk => by
      obtain ⟨⟨c, hc⟩, hn⟩ := (m k).mp hk
      simp only [stN, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd hn (by decide)
      · rfl
    have mem : 2 ∈ bad := (m 2).mpr ⟨⟨.el 6, by simp [stN]⟩, by decide⟩
    have nd := nd (by decide)
    match bad, only, mem, nd with
    | [x], o, _, _ => rw [o x (by simp)]
    | x :: y :: t, o, _, nd => rw [o x (by simp), o y (by simp)] at nd; simp at nd
  have ev : vs = [9, 6, 5].map .el := by
    match vs, r with
    | [v1, v2, v3], ⟨h1, h2, h3, _⟩ =>
      simp only [ValueFor, stN, List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1 h2 h3
      have g1 : v1 = .el 9 := by
        rcases h1 with ⟨k, ⟨rfl, _⟩ | ⟨rfl, _⟩, q⟩ | ⟨_, q⟩
        · exact absurd q (by decide)
        · exact absurd q (by decide)
        · exact q
      have g2 : v2 = .el 6 := by
        rcases h2 with ⟨k, ⟨rfl, _⟩ | ⟨rfl, q2⟩, q⟩ | ⟨q, _⟩
        · exact absurd q (by decide)
        · exact q2
        · exact absurd (q (2, .el 6) (.inr rfl)) (by decide)
      have g3 : v3 = .el 5 := by
        rcases h3 with ⟨k, ⟨rfl, q2⟩ | ⟨rfl, _⟩, q⟩ | ⟨q, _⟩
        · exact q2
        · exact absurd q (by decide)
        · exact absurd (q (1, .el 5) (.inl rfl)) (by decide)
      rw [g1, g2, g3]; rfl
  refine ⟨?_, by rw [e2]; rfl, by rw [e3]; rfl, ?_⟩
  · rw [e, eb]; show "dict contains fields not in fieldnames: " ++ ", ".intercalate ([2].map prN) = _; decide +kernel
  · rw [e3]; exact pullN_is _ 5 s' (by decide) (ev ▸ y)

/-- The keys are not tested; they are tested for 'ignore' too; the names that the dict has not are the wrong ones; a missing value is restkey -/
theorem dr_wrong :
    ¬DictRowLaw (fun O _ => rowGen (W0 O)) (fun O => genStep (W0 O)) ∧
    ¬DictRowLaw (fun O n a b s => dictToList (W0 O) n a b { s with raises := true }) (fun O => genStep (W0 O)) ∧
    ¬DictRowLaw (fun O n a b s => match firstErr (fun k => if s.d.any (fun p => O.eq p.1 k) then none else some (.valueError "missing")) (s.names.getD []) with
      | some e => if s.raises then (.error e, s) else rowGen (W0 O) a b s
      | none => dictToList (W0 O) n a b s) (fun O => genStep (W0 O)) ∧
    ¬DictRowLaw (fun O => dictToList (W0 O)) (fun O a b c s => genStep (W0 O) a b c { s with restval := s.restkey }) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> obtain ⟨N, h⟩ := dr_at h <;> obtain ⟨a, b, c, d⟩ := h (N + 9) (by omega)
  · exact no a
  · exact absurd (b.symm.trans (show _ = "dict contains fields not in fieldnames: b" from rfl)) (by decide)
  · exact absurd (c.symm.trans (show _ = "missing" from rfl)) (by decide)
  · exact absurd (d.symm.trans (show _ = [8, 6, 5] from rfl)) (by decide)
end PyLean.TextLibs.Rt.CsvRow
