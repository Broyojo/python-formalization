import PyLean.CoreLibs.EnumDC.EnumBuild

/-! `len(E)` and `E[name]`, Lib/enum.py:812-816 and :800-804, CPython 3.15.2. -/

namespace PyLean.CoreLibs.EnumDC.Mend

open PyLean PyLean.CoreLibs.EnumDC

/-- For the class that a body of `name = value` lines builds: `E[name]` is the member that the first line
with this value defines, and `KeyError` for a name that is not in the body; `len(E)` is the number of
lines whose value is not in an earlier line, so that aliases do not count. -/
def NamesOf (getItem : EClass → Name → Py Name) (len : EClass → Nat) : Prop :=
  ∀ body : List (Name × EV), (body.map Prod.fst).Nodup → ∃ c, ({} : EClass).build body = .ok c ∧
    (∀ n v, (n, v) ∈ body → ∃ m, canon body v = some m ∧ getItem c n = .ok m) ∧
    (∀ n, n ∉ body.map Prod.fst → (getItem c n).raises "KeyError") ∧
    len c = (body.filter fun p => canon body p.2 == some p.1).length

def Names : Prop := NamesOf EClass.getItem EClass.len

theorem names_proven : Names := by
  intro body hb
  obtain ⟨c, h1, h2, _, _, _, h6, h7, _, _, h10⟩ := memberRoundTrip_proven body hb
  refine ⟨c, h1, fun n v h => ?_, fun n h => ?_, ?_⟩
  · obtain ⟨m, a, b, _⟩ := h2 n v h
    exact ⟨m, a, b⟩
  · have : c.memberMap.lookup n = none := by
      cases hl : c.memberMap.lookup n with
      | none => rfl
      | some m => exact absurd ((h10 n).1 (by rw [hl]; rfl)) h
    simp [EClass.getItem, this, Py.raises, PyExc.className]
  · have hn : ((body.filter fun p => canon body p.2 == some p.1).map Prod.fst).Nodup :=
      hb.sublist (List.filter_sublist.map _)
    have hp : c.memberNames.Perm ((body.filter fun p => canon body p.2 == some p.1).map Prod.fst) := by
      refine (List.perm_ext_iff_of_nodup h7 hn).2 fun m => ?_
      rw [h6 m]
      constructor
      · rintro ⟨v, hv⟩
        exact List.mem_map.2 ⟨(m, v), List.mem_filter.2 ⟨canon_mem hv, by simp [hv]⟩, rfl⟩
      · intro h
        obtain ⟨⟨n, v⟩, h3, rfl⟩ := List.mem_map.1 h
        exact ⟨v, by simpa using (List.mem_filter.1 h3).2⟩
    have := hp.length_eq
    rwa [List.length_map] at this

/-- `None` for an unknown name, here the empty name (the review's). -/
theorem noKeyError_wrong (l) : ¬ NamesOf (fun c n => .ok ((c.memberMap.lookup n).getD default)) l := fun h => by
  obtain ⟨c, _, _, h2, _⟩ := h [] .nil
  exact absurd (h2 default (by simp)) (by simp [Py.raises])
/-- The number of members plus one. -/
theorem plusOne_wrong (g) : ¬ NamesOf g (fun c => c.memberNames.length + 1) := fun h => by
  obtain ⟨c, h1, _, _, h3⟩ := h [] .nil
  have : c.memberNames.length + 1 = 0 := h3
  omega

/-- `len(_member_map_)`, the number of lines: aliases counted. -/
theorem lines_wrong (g) : ¬ NamesOf g (fun c => c.memberMap.length) := fun h => by
  obtain ⟨c, h1, _, _, h3⟩ := h [(['A'], .atom (.int 1)), (['B'], .atom (.int 1))] (by decide)
  have e : (({} : EClass).build [(['A'], .atom (.int 1)), (['B'], .atom (.int 1))]).toOption.map (fun c => c.memberMap.length) = some 2 := by
    decide +kernel
  rw [h1] at e
  have e2 : c.memberMap.length = 2 := by simpa [Except.toOption] using e
  rw [show (fun c : EClass => c.memberMap.length) c = c.memberMap.length from rfl, e2] at h3
  exact absurd h3 (by decide +kernel)

end PyLean.CoreLibs.EnumDC.Mend
