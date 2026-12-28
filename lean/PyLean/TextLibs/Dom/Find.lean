import PyLean.TextLibs.Dom.Node

/-! getElementsByTagName and getElementsByTagNameNS give the descendants in document order. -/

namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-- `Order h l d`: `d` is the document order of the nodes in `l` and all that is below them: each node, then what is below it, then the nodes after it. There is such a `d` just when no node is below itself and the tree is finite. -/
inductive Order (h : H) : List Nat → List Nat → Prop
  | nil : Order h [] []
  | cons (c : Nat) (r d e : List Nat) : Order h (h.nd c).kids d → Order h r e → Order h (c :: r) (c :: (d ++ e))

/-- Children have the types that the class of their parent takes, and the classes that take none have none. -/
structure Typed (h : H) : Prop where
  kids : ∀ p, ∀ c ∈ (h.nd p).kids, (h.nd c).ty ∈ childTypes (h.nd p).ty
  /-- xml.dom.minidom has no class for an entity reference. -/
  noRef : ∀ n, (h.nd n).ty ≠ 5

def named (h : H) (name : T) (c : Nat) : Bool := (h.nd c).ty == 1 && (name == star || (h.nd c).name == name)
def namedNS (h : H) (uri : Option T) (loc : T) (c : Nat) : Bool := (h.nd c).ty == 1 && ((loc == star || localName h c == some loc) && (uri == some star || (h.nd c).ns == uri))

def FindLaw : Prop := ∀ (h : H) (p : Nat) (d : List Nat), Typed h → Order h (h.nd p).kids d → ∃ n0, ∀ n, n0 ≤ n →
  (∀ name, byTag h name n p [] = some (d.filter (named h name))) ∧
  (∀ uri loc, byNS h uri loc n p [] = some (d.filter (namedNS h uri loc)))

theorem noBelow {h : H} (t : Typed h) (c p : Nat) (hc : c ∈ (h.nd p).kids) (h1 : (h.nd c).ty ≠ 1) : (h.nd c).kids = [] := by
  have a := t.kids p c hc
  have b := t.noRef c
  cases e : (h.nd c).kids with
  | nil => rfl
  | cons k r =>
    have k1 := t.kids c k (by rw [e]; simp)
    exfalso
    generalize (h.nd c).ty = ct at a b h1 k1
    generalize (h.nd p).ty = pt at a
    have : ct ∈ [1, 3, 4, 5, 7, 8, 12, 10] := by unfold childTypes at a; split at a <;> simp_all <;> omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [childTypes]

theorem byTag_succ (h : H) (name : T) (n p : Nat) (rc : List Nat) : byTag h name (n + 1) p rc = byTagLoop h (byTag h name n) name (h.nd p).kids rc := rfl
theorem byNS_succ (h : H) (uri : Option T) (loc : T) (n p : Nat) (rc : List Nat) : byNS h uri loc (n + 1) p rc = byNSLoop h (byNS h uri loc n) uri loc (h.nd p).kids rc := rfl

theorem order_find {h : H} (t : Typed h) {l d : List Nat} (o : Order h l d) (hl : ∃ p, ∀ c ∈ l, c ∈ (h.nd p).kids) : ∃ n0, ∀ n, n0 ≤ n →
    (∀ name rc, byTagLoop h (byTag h name n) name l rc = some (rc ++ d.filter (named h name))) ∧
    (∀ uri loc rc, byNSLoop h (byNS h uri loc n) uri loc l rc = some (rc ++ d.filter (namedNS h uri loc))) := by
  induction o with
  | nil => exact ⟨0, fun n _ => ⟨fun name rc => by simp [byTagLoop], fun uri loc rc => by simp [byNSLoop]⟩⟩
  | cons c r d e o1 _ ih1 ih2 =>
    obtain ⟨p, hp⟩ := hl
    obtain ⟨n1, i1⟩ := ih1 ⟨c, fun _ h => h⟩
    obtain ⟨n2, i2⟩ := ih2 ⟨p, fun x hx => hp x (.tail _ hx)⟩
    refine ⟨max (n1 + 1) n2, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have a1 := i1 m (by omega)
    have a2 := i2 (m + 1) (by omega)
    constructor
    · intro name rc
      unfold byTagLoop
      simp only [byTag_succ, a1.1, a2.1]
      by_cases x : (h.nd c).ty = 1 ∧ (name = star ∨ (h.nd c).name = name)
      · have : named h name c = true := by simp [named, x.1, x.2]
        rw [if_pos x]; simp [List.filter_cons, this]
      · have : named h name c = false := by simpa [named] using x
        rw [if_neg x]; simp [List.filter_cons, this]
    · intro uri loc rc
      unfold byNSLoop
      by_cases y : (h.nd c).ty = 1
      · simp only [byNS_succ, y, if_true, a1.2, a2.2]
        by_cases x : (loc = star ∨ localName h c = some loc) ∧ (uri = some star ∨ (h.nd c).ns = uri)
        · have : namedNS h uri loc c = true := by simpa [namedNS, y] using x
          rw [if_pos x]; simp [List.filter_cons, this]
        · have : namedNS h uri loc c = false := by simpa [namedNS, y] using x
          rw [if_neg x]; simp [List.filter_cons, this]
      · have k := noBelow t c p (hp c (.head _)) y
        rw [k] at o1
        cases o1
        have : namedNS h uri loc c = false := by simp [namedNS, y]
        rw [if_neg y, a2.2]; simp [List.filter_cons, this]

theorem findLaw_proven : FindLaw := by
  intro h p d t o
  obtain ⟨n0, i⟩ := order_find t o ⟨p, fun _ h => h⟩
  refine ⟨n0 + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := i m (by omega)
  exact ⟨fun name => by simp [byTag, this.1], fun uri loc => by simp [byNS, this.2]⟩
end PyLean.TextLibs.Dom
