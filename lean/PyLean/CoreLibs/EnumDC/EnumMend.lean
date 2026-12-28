import PyLean.CoreLibs.EnumDC.EnumBuild

/-! `len(E)` and `E[name]`, Lib/enum.py:812-816 and :800-804, CPython 3.15.2. -/

namespace PyLean.CoreLibs.EnumDC.Mend

open PyLean PyLean.CoreLibs.EnumDC

/-- A name that makes a member in the body of a class named `cls`: no `_sunder_`, no `__dunder__`, no private name `_cls__x` (`EnumDict.__setitem__`,
Lib/enum.py:361-398), not `mro` and not empty (:500-504). -/
def PlainName (cls n : Name) : Bool := !isSunder n && !isDunder n && !isPrivate cls n && n != "mro".toList && n != []

/-- A value that makes a member as it is: no descriptor, no `nonmember()` or `member()`, no `auto()`, no class defined in the body. -/
def plainValue : EV → Bool
  | .atom a => !a.isAuto
  | .tup l => l.all fun a => !a.isAuto
  | .robj _ _ => true
  | _ => false

/-- A body of `name = value` lines with distinct names, each of which makes a member or an alias. -/
def Plain (cls : Name) (body : List (Name × EV)) : Prop :=
  (body.map Prod.fst).Nodup ∧ ∀ p ∈ body, PlainName cls p.1 = true ∧ plainValue p.2 = true

/-- For the class `cls` that such a body builds: `E[name]` is the member that the first line
with this value defines, and `KeyError` for a name that is not in the body; `len(E)` is the number of
lines whose value is not in an earlier line, so that aliases do not count. -/
def NamesOf (getItem : EClass → Name → Py Name) (len : EClass → Nat) : Prop :=
  ∀ (cls : Name) (body : List (Name × EV)), Plain cls body → ∃ c, ({} : EClass).build body = .ok c ∧
    (∀ n v, (n, v) ∈ body → ∃ m, canon body v = some m ∧ getItem c n = .ok m) ∧
    (∀ n, n ∉ body.map Prod.fst → (getItem c n).raises "KeyError") ∧
    len c = (body.filter fun p => canon body p.2 == some p.1).length

def Names : Prop := NamesOf EClass.getItem EClass.len

theorem names_proven : Names := by
  intro cls body hb
  replace hb := hb.1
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
  obtain ⟨c, _, _, h2, _⟩ := h ['E'] [] ⟨.nil, by simp⟩
  exact absurd (h2 default (by simp)) (by simp [Py.raises])
/-- The number of members plus one. -/
theorem plusOne_wrong (g) : ¬ NamesOf g (fun c => c.memberNames.length + 1) := fun h => by
  obtain ⟨c, h1, _, _, h3⟩ := h ['E'] [] ⟨.nil, by simp⟩
  have : c.memberNames.length + 1 = 0 := h3
  omega

/-- `len(_member_map_)`, the number of lines: aliases counted. -/
theorem lines_wrong (g) : ¬ NamesOf g (fun c => c.memberMap.length) := fun h => by
  obtain ⟨c, h1, _, _, h3⟩ := h ['E'] [(['A'], .atom (.int 1)), (['B'], .atom (.int 1))] ⟨by decide, by decide +kernel⟩
  have e : (({} : EClass).build [(['A'], .atom (.int 1)), (['B'], .atom (.int 1))]).toOption.map (fun c => c.memberMap.length) = some 2 := by
    decide +kernel
  rw [h1] at e
  have e2 : c.memberMap.length = 2 := by simpa [Except.toOption] using e
  rw [show (fun c : EClass => c.memberMap.length) c = c.memberMap.length from rfl, e2] at h3
  exact absurd h3 (by decide +kernel)

/-- The value in place of the canonical member: an alias gives itself. -/
theorem aliasItself_wrong (l) : ¬ NamesOf (fun c n => (c.getItem n).map fun _ => n) l := fun h => by
  obtain ⟨c, h1, h2, _, _⟩ := h ['E'] [(['A'], .atom (.int 1)), (['B'], .atom (.int 1))] ⟨by decide, by decide +kernel⟩
  obtain ⟨m, a, b⟩ := h2 ['B'] (.atom (.int 1)) (by simp)
  have a : some ['A'] = some m := a
  cases a
  have b : (c.getItem ['B']).map (fun _ => ['B']) = .ok ['A'] := b
  cases hq : c.getItem ['B'] with
  | error e => rw [hq] at b; cases b
  | ok x => rw [hq] at b; exact absurd (show (['B'] : Name) = ['A'] from Except.ok.inj b) (by decide)

/-- Why the names have to be plain (run on 3.15.2): `_x_` and `mro` are the ValueError of the class statement, and `__a__` and `_E__p` make no
member, so that a class with only these is empty. -/
theorem notPlain : PlainName ['E'] "_x_".toList = false ∧ PlainName ['E'] "mro".toList = false ∧
    PlainName ['E'] "__a__".toList = false ∧ PlainName ['E'] "_E__p".toList = false ∧ PlainName ['E'] "_x".toList = true := by decide +kernel

end PyLean.CoreLibs.EnumDC.Mend
