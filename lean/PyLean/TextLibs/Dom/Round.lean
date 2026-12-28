import PyLean.TextLibs.Dom.ReadLaw
import PyLean.TextLibs.Dom.Misc

/-! `toxml` and a reader of its own; the texts of `repr`; exceptions and filters -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-- The text of `x.toxml()`, for a Document without the declaration that stands before it, read back is the tree of x again. -/
def RoundLaw : Prop := ∀ (codec : T → Option (T → T)) (h : H) (x : Nat) (f : Fo), f.fit →
  ((h.nd x).ty = 9 ∧ Rep h (h.nd x).kids f) ∨ ((h.nd x).ty ≠ 9 ∧ Rep h [x] f) → ∃ n0, ∀ n, n0 ≤ n →
  ∃ h' t, Ens h h' ∧ toxml codec n x none none h = (.ok ((if (h.nd x).ty = 9 then cs "<?xml version=\"1.0\" ?>" else []) ++ t), h') ∧ readXml n t = some f
theorem roundLaw_proven : RoundLaw := by
  intro codec h x f hf hx
  obtain ⟨s, n1, r⟩ := backLaw_proven f hf
  have b0 : Blank [] := fun _ h => by cases h
  obtain ⟨n2, i⟩ := toXmlLaw_proven codec h x f none none [] [] s b0 b0 hx
  refine ⟨max n1 n2, fun n hn => ?_⟩
  obtain ⟨h', E, q1, q2⟩ := i n (by omega)
  refine ⟨h', plain f, E, ?_, r n (by omega)⟩
  rw [q2, q1]
  by_cases t : (h.nd x).ty = 9
  · simp only [Option.map_none, t, if_true, List.append_nil]; rfl
  · simp only [Option.map_none, t, if_false]; rfl

/-! ### `repr`, `isSameNode`, `attributes` -/
def isSameNode (a b : Nat) : Bool := a == b
/-- `Element._get_attributes`: the element with its dicts, and the two dicts and the element that the new map holds -/
def getAttributes (e : Nat) (h : H) : (Option (List (T × Nat)) × Option (List (Key × Nat)) × Nat) × H :=
  let h := ensure e h
  (((h.nd e).attrs, (h.nd e).attrsNS, e), h)
/-- `DOMException.__init__` (__init__.py:66-70): `base` says if the class is DOMException itself; `args` go to Exception. -/
def domExceptionInit (base : Bool) (args : List Nat) : Except E (List Nat) := if base then .error (err "RuntimeError" "DOMException should not be instantiated directly") else .ok args
/-- `NodeFilter.acceptNode` (NodeFilter.py:26-27) -/
def acceptNode (node : Nat) : Except E Nat := .error ⟨"NotImplementedError", []⟩
def ReprLaw : Prop := ∀ (h : H) (n : Nat),
  ((h.nd n).ty = 1 → rep h n = cs "<DOM Element: " ++ (h.nd n).name ++ cs " at " ++ addr n ++ cs ">") ∧
  (∀ c, ((h.nd n).ty, c) ∈ [(3, "Text"), (4, "CDATASection"), (8, "Comment")] →
    ((h.nd n).data.length ≤ 10 → rep h n = cs "<DOM " ++ cs c ++ cs " node \"" ++ UnicodeObj.unicodeRepr (h.nd n).data ++ cs "\">") ∧
    ∀ a b, (h.nd n).data = a ++ b → a.length = 10 → b ≠ [] → rep h n = cs "<DOM " ++ cs c ++ cs " node \"" ++ UnicodeObj.unicodeRepr a ++ cs "...\">") ∧
  (∀ m, isSameNode n m = true ↔ n = m) ∧
  ((h.nd n).attrs ≠ none → getAttributes n h = (((h.nd n).attrs, (h.nd n).attrsNS, n), h)) ∧
  ((h.nd n).attrs = none → (getAttributes n h).1 = (some [], some [], n) ∧ (getAttributes n h).2.top = h.top ∧ ∀ x, (getAttributes n h).2.nd x = if x = n then { h.nd n with attrs := some [], attrsNS := some [] } else h.nd x)
theorem reprLaw_proven : ReprLaw := by
  intro h n
  refine ⟨fun t => by unfold rep; simp only [t, if_true], fun c hc => ?_, fun m => by simp [isSameNode], fun ha => by unfold getAttributes ensure; simp only [if_neg ha], fun ha => ?_⟩
  · have key : rep h n = cdRepr c (h.nd n).data := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
      unfold rep
      rcases hc with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> simp [t, className]
    rw [key]; unfold cdRepr
    refine ⟨fun hl => ?_, fun a b hd hl hb => ?_⟩
    · rw [List.take_of_length_le hl, if_neg (by omega)]; simp
    · have : (h.nd n).data.length > 10 := by rw [hd, List.length_append, hl]; have := List.length_pos_iff.2 hb; omega
      rw [if_pos this, hd, ← hl, List.take_left]; simp only [List.append_assoc]; rfl
  · unfold getAttributes ensure; simp only [if_pos ha, sAttrs, sAttrsNS, upd_nd, if_true]
    refine ⟨by simp, by simp [H.upd], fun x => ?_⟩
    by_cases e : x = n
    · subst e; simp
    · simp [e]
def RaiseLaw : Prop := (∀ args, domExceptionInit true args = .error ⟨"RuntimeError", [.s (cs "DOMException should not be instantiated directly")]⟩) ∧ (∀ args, domExceptionInit false args = .ok args) ∧ ∀ node, acceptNode node = .error ⟨"NotImplementedError", []⟩
theorem raiseLaw_proven : RaiseLaw := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
/-- `repr` of a TypeInfo: with the namespace if it is neither None nor empty -/
def TypeInfoLaw : Prop := ∀ (quote : T → T) (name : T),
  (∀ ns, ns = none ∨ ns = some [] → typeInfoRepr quote ns name = cs "<TypeInfo " ++ quote name ++ cs ">") ∧
  ∀ u, u ≠ [] → typeInfoRepr quote (some u) name = cs "<TypeInfo " ++ quote name ++ cs " (from " ++ quote u ++ cs ")>"
theorem typeInfoLaw_proven : TypeInfoLaw := by
  intro quote name
  refine ⟨fun ns h => by rcases h with rfl | rfl <;> rfl, fun u h => ?_⟩
  cases u with
  | nil => exact absurd rfl h
  | cons c r => rfl
/-- `getNamedItem`, `getNamedItemNS` (:586-596): `try: return self._attrs[name]`, `except KeyError: return None` -/
def getNamedItem (e : Nat) (n : T) (h : H) : Option Nat := match mapGet e n h with | .ok a => some a | .error _ => none
def getNamedItemNS (e : Nat) (k : Key) (h : H) : Option Nat := match mapGetNS e k h with | .ok a => some a | .error _ => none
def NamedItemLaw : Prop := ∀ (h : H) (e : Nat) (l : List Nat), Has h e l →
  (∀ a ∈ l, getNamedItem e (h.nd a).name h = some a ∧ getNamedItemNS e (keyOf h a) h = some a) ∧
  (∀ n, n ∉ l.map (fun a => (h.nd a).name) → getNamedItem e n h = none) ∧ (∀ k, k ∉ l.map (keyOf h) → getNamedItemNS e k h = none)
theorem namedItemLaw_proven : NamedItemLaw := by
  intro h e l w
  have t := has_tables w
  refine ⟨fun a ha => ⟨?_, ?_⟩, fun n hn => ?_, fun k hk => ?_⟩
  · unfold getNamedItem mapGet; rw [t.1, dget_mem (fun a => (h.nd a).name) w.names ha]
  · unfold getNamedItemNS mapGetNS; rw [t.2, dget_mem (keyOf h) w.keys ha]
  · unfold getNamedItem mapGet; rw [t.1, dget_none (f := fun a => (h.nd a).name) (l := l) (k := n) hn]
  · unfold getNamedItemNS mapGetNS; rw [t.2, dget_none (f := keyOf h) (l := l) (k := k) hk]
end PyLean.TextLibs.Dom
