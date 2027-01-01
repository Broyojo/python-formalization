import PyLean.CoreLibs.Imf.Proofs

/-! The laws of Imf leave one answer for each function. -/

namespace PyLean.CoreLibs.Imf
open PyLean.CoreLibs.Flp (T cs)

section
variable {F : Fns} (q : Law F)
include q
theorem resolve_det name l alias : F.resolve name l alias = resolve_ name l alias := by
  have h := q.resolve name l alias
  have k := law.resolve name l alias
  rcases first_or (fun e : T × Option T => e.1 = name) l with a | ⟨a, ⟨n, orig⟩, b, hl, hp, ha⟩
  · exact (h.1 a).trans (k.1 a).symm
  · have hp : n = name := hp
    subst hp
    by_cases c : alias = none
    · exact ((h.2 a orig b hl ha).1 c).trans ((k.2 a orig b hl ha).1 c).symm
    · exact ((h.2 a orig b hl ha).2 c).trans ((k.2 a orig b hl ha).2 c).symm
variable {O S : Type} (W : World O S)
theorem useFrozen_det s : F.useFrozen W s = useFrozen_ W s := Bool.eq_iff_iff.2 ((q.useFrozen W s).trans (useFrozen_is W s).symm)
theorem names_det s : F.names W s = names_ W s := by
  have h := q.names W s
  have k := law.names W s
  rcases hc : (W.call .newList s).1 with _ | names
  · exact (h.1 hc).trans (k.1 hc).symm
  · have h := h.2 names hc
    have k := k.2 names hc
    rw [useFrozen_det q W] at h
    have a := names_is W names (W.call .newList s).2 (useFrozen_ W (W.call .newList s).2)
    revert a
    generalize andThen_ _ _ = z
    intro a
    obtain ⟨ok, t⟩ := z
    have h := h ok t a
    have k := k ok t a
    cases ok with
    | true => exact (h.1 rfl).trans (k.1 rfl).symm
    | false => exact (h.2 rfl).trans (k.2 rfl).symm
theorem setError_det st name s : F.setError W st name s = setError_ W st name s := by
  have h := q.setError W st name s
  have k := law.setError W st name s
  cases st with
  | okay => exact (h.1 rfl).trans (k.1 rfl).symm
  | badName => exact says_one W (h.2.1 (.inl rfl)) (k.2.1 (.inl rfl))
  | notFound => exact says_one W (h.2.1 (.inr rfl)) (k.2.1 (.inr rfl))
  | disabled => exact says_one W (h.2.2.1 rfl) (k.2.2.1 rfl)
  | excluded => exact says_one W (h.2.2.2.1 rfl) (k.2.2.2.1 rfl)
  | invalid => exact says_one W (h.2.2.2.2 rfl) (k.2.2.2.2 rfl)
theorem lookUp_det name s : F.lookUp W name s = lookUp_ W name s := by
  have h := q.lookUp W name s
  rw [useFrozen_det q W] at h
  exact first_one h (law.lookUp W name s)
theorem unmarshal_det info s : F.unmarshal W info s = unmarshal_ W info s := by
  have h := q.unmarshal W info s
  have k := law.unmarshal W info s
  rcases hc : (W.call (.read info.data info.size) s).1 with _ | o
  · exact (h.1 hc).trans ((congrArg (Prod.mk none) (setError_det q W _ _ _)).trans (k.1 hc).symm)
  · cases hi : W.isCode o with
    | true => exact ((h.2 o hc).1 hi).trans ((k.2 o hc).1 hi).symm
    | false => exact ((h.2 o hc).2 hi).trans ((k.2 o hc).2 hi).symm
theorem isBuiltin_det name l : F.isBuiltin W name l = isBuiltin_ W name l := by
  have h := q.isBuiltin W name l
  have k := law.isBuiltin W name l
  rcases first_or (fun e : T × Bool => W.equals name e.1 = true) l with a | ⟨a, ⟨n, init⟩, b, hl, hp, ha⟩
  · have a := fun e he => Bool.eq_false_iff.2 (a e he)
    exact (h.1 a).trans (k.1 a).symm
  · have ha := fun e he => Bool.eq_false_iff.2 (ha e he)
    exact (h.2 a n init b hl hp ha).trans (k.2 a n init b hl hp ha).symm
theorem isBuiltinObj_det name s : F.isBuiltinObj W name s = isBuiltinObj_ W name s := by
  rw [q.isBuiltinObj W name s, isBuiltin_det q W]; rfl
theorem namesObj_det s : F.namesObj W s = namesObj_ W s := (q.namesObj W s).trans (names_det q W s)
variable [DecidableEq O]
theorem find_det name info s : F.find W name info s = find_ W name info s := by
  have h := (q.find W name info s).2
  have k := (law.find W name info s).2
  have e : F.resolve = resolve_ := funext fun a => funext fun b => funext fun c => resolve_det q a b c
  rw [e] at h
  by_cases c : name = none ∨ name = some W.nothing
  · exact (h.1 c).trans (k.1 c).symm
  · rcases name with _ | o
    · exact absurd (.inl rfl) c
    · have n : o ≠ W.nothing := fun h => c (.inr (congrArg some h))
      have h := h.2 o rfl n
      have k := k.2 o rfl n
      rcases hu : (W.utf8 o s).1 with _ | m
      · exact (h.1 hu).trans (k.1 hu).symm
      · have h := h.2 m hu
        have k := k.2 m hu
        rw [lookUp_det q W] at h
        rcases hl : lookUp_ W m (W.utf8 o s).2 with _ | p
        · exact (h.1 hl).trans (k.1 hl).symm
        · obtain ⟨h1, i, h2, h3⟩ := h.2 p hl
          obtain ⟨k1, j, k2, k3⟩ := k.2 p hl
          obtain ⟨a, b⟩ := tells_one W h2 k2
          subst b
          exact Prod.ext a (Prod.ext (h3.trans k3.symm) (h1.trans k1.symm))
theorem find_info (name : O) (s : St O S) : ∃ st i t, find_ W (some name) (some {}) s = (st, some i, t) := by
  obtain ⟨j, hj⟩ := find_some W (some name) {} s
  exact ⟨_, j, _, Prod.ext rfl (Prod.ext hj rfl)⟩
theorem isPackage_det name s : F.isPackage W name s = isPackage_ W name s := by
  obtain ⟨st, i, t, h⟩ := find_info q W name s
  have a := q.isPackage W name s st i t ((find_det q W _ _ _).trans h)
  have b := law.isPackage W name s st i t h
  by_cases c : st = .okay ∨ st = .excluded
  · exact (a.1 c).trans (b.1 c).symm
  · have c1 := fun h => c (.inl h)
    have c2 := fun h => c (.inr h)
    exact (a.2 c1 c2).trans ((congrArg (Prod.mk none) (setError_det q W _ _ _)).trans (b.2 c1 c2).symm)
theorem isFrozen_det name s : F.isFrozen W name s = isFrozen_ W name s := by
  obtain ⟨st, i, t, h⟩ := find_info q W name s
  have a := q.isFrozen W name s st _ t ((find_det q W _ _ _).trans h)
  have b := law.isFrozen W name s st _ t h
  by_cases c : st = .okay
  · exact (a.1 c).trans (b.1 c).symm
  · exact (a.2 c).trans (b.2 c).symm
theorem findFrozen_det name withdata s : F.findFrozen W name withdata s = findFrozen_ W name withdata s := by
  obtain ⟨st, i, t, h⟩ := find_info q W name s
  have a := q.findFrozen W name withdata s st i t ((find_det q W _ _ _).trans h)
  have b := law.findFrozen W name withdata s st i t h
  by_cases c : st = .notFound ∨ st = .disabled ∨ st = .badName
  · exact (a.1 c).trans (b.1 c).symm
  by_cases d : st = .excluded ∨ st = .invalid
  · exact (a.2.1 d).trans ((congrArg (Prod.mk none) (setError_det q W _ _ _)).trans (b.2.1 d).symm)
  have e : st = .okay := by cases st <;> simp_all
  have a := a.2.2 e
  have b := b.2.2 e
  have go (x : O) (u) (h0 : withdata = 0 → x = W.nothing ∧ u = t) (h1 : withdata ≠ 0 → W.call (.view i.data i.size 256) t = (some x, u)) : F.findFrozen W name withdata s = findFrozen_ W name withdata s := by
    have a := a.2 x u h0 h1
    have b := b.2 x u h0 h1
    rcases ho : i.origname with _ | n
    · exact (a.1 (.inl ho)).trans (b.1 (.inl ho)).symm
    · by_cases hn : n = []
      · subst hn; exact (a.1 (.inr ho)).trans (b.1 (.inr ho)).symm
      · have a := a.2 n ho hn
        have b := b.2 n ho hn
        rcases hc : (W.call (.str n) u).1 with _ | o
        · exact (a.1 hc).trans (b.1 hc).symm
        · exact (a.2 o hc).trans (b.2 o hc).symm
  by_cases w : withdata = 0
  · exact go W.nothing t (fun _ => ⟨rfl, rfl⟩) fun h => absurd w h
  · rcases hv : W.call (.view i.data i.size 256) t with ⟨_ | x, u⟩
    · have v : (W.call (.view i.data i.size 256) t).1 = none := by rw [hv]
      exact (a.1 w v).trans (b.1 w v).symm
    · exact go x u (fun h => absurd h w) fun _ => hv
/-- None has no buffer. -/
theorem getObject_det name data s (hn : W.isBuffer W.nothing = false) : F.getObject W name data s = getObject_ W name data s := by
  have a := q.getObject W name data s hn
  have b := law.getObject W name data s hn
  cases hb : W.isBuffer data with
  | true =>
    have a := a.1 hb
    have b := b.1 hb
    rcases hg : (W.getBuffer data s).1 with _ | l
    · exact (a.1 hg).trans (b.1 hg).symm
    · by_cases hl : l = []
      · subst hl; exact (a.2.1 hg).trans ((congrArg (Prod.mk none) (setError_det q W _ _ _)).trans (b.2.1 hg).symm)
      · have a := a.2.2 l hg hl
        rw [unmarshal_det q W] at a
        exact a.trans (b.2.2 l hg hl).symm
  | false =>
    by_cases hd : data = W.nothing
    · obtain ⟨st, i, t, h⟩ := find_info q W name s
      have a := a.2.2 hd st i t ((find_det q W _ _ _).trans h)
      have b := b.2.2 hd st i t h
      by_cases c : st = .okay
      · exact (a.2 c).trans ((unmarshal_det q W _ _).trans (b.2 c).symm)
      · exact (a.1 c).trans ((congrArg (Prod.mk none) (setError_det q W _ _ _)).trans (b.1 c).symm)
    · exact (a.2.1 hb hd).trans (b.2.1 hb hd).symm
end
end PyLean.CoreLibs.Imf
