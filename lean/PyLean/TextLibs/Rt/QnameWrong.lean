import PyLean.TextLibs.Rt.Qname
import PyLean.TextLibs.Rt.TimeWrong

/-! Wrong functions for the law of Qname.lean, and what is false of `_qname` itself: that an element does not declare one prefix twice -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
/-- A target 0 with the stacks 1 and 2 and the dict 3 -/
def tgtSt (D N : List Ns) (M : Ns) (rw : Bool) : St := stOf [(0, "_declared_ns_stack", .obj 1), (0, "_ns_stack", .obj 2), (0, "_prefix_map", .obj 3), (0, "_rewrite_prefixes", .bool rw), (1, "[]", frV D), (2, "[]", frV N), (3, "[]", .dct (M.map fun x => (.str x.1, .str x.2)))]
theorem tgt_ok (D N : List Ns) (M : Ns) (rw : Bool) : Tgt 0 1 2 3 D N M rw (tgtSt D N M rw) := ⟨by decide, by simp [tgtSt, stOf], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- What comes out, and the declarations afterwards -/
def seenQ (r : Rv V) : List Nat := gave (see r) ++ (match r.2.heap 1 "[]" with | some v => enc v | none => [])
def xx : T := cs "x"
def yy : T := cs "y"
def nsA : T := cs "u1"
def nsB : T := cs "u2"
theorem qn_at {f : Nat → V × V × Option V → Mv V} (h : QnameLaw f) :
    seenQ (f 9 (.obj 0, .str (cs "{u1}t"), none) (tgtSt [[(nsA, xx)], [(nsB, xx)]] [[(nsA, xx)], [(nsB, xx)]] [] false)) = 0 :: enc (nameV xx (cs "t") nsA) ++ enc (frV [[(nsA, xx)], [(nsB, xx), (nsA, xx)]]) ∧
    seenQ (f 9 (.obj 0, .str (cs "{u1}t"), none) (tgtSt [[(nsA, xx)], [(nsA, yy)]] [] [] false)) = 0 :: enc (nameV yy (cs "t") nsA) ++ enc (frV [[(nsA, xx)], [(nsA, yy)]]) ∧
    seenQ (f 9 (.obj 0, .str (cs "{a}b}c"), none) (tgtSt [[(cs "a}b", xx)]] [] [] false)) = 0 :: enc (nameV xx (cs "c") (cs "a}b")) ++ enc (frV [[(cs "a}b", xx)]]) ∧
    seenQ (f 9 (.obj 0, .str (cs "{u1}t"), none) (tgtSt [[]] [] [] true)) = 0 :: enc (nameV (cs "n0") (cs "t") nsA) ++ enc (frV [[(nsA, cs "n0")]]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (h 9 _ 0 1 2 3 [[(nsA, xx)], [(nsB, xx)]] [[(nsA, xx)], [(nsB, xx)]] [] false (cs "{u1}t") none (tgt_ok _ _ _ _) (by decide) (by decide) (by decide) (by decide) (.inl rfl)).2 nsA (cs "t") (.inr ⟨rfl, .inl ⟨rfl, by decide⟩⟩)
    obtain ⟨a, b⟩ := ((this.2 (by
      rintro ⟨p, x, y, e, hp, _⟩
      match x, e with
      | [], e => exact absurd (show nsB = nsA from congrArg Prod.fst (List.cons.inj e).1) (by decide)
      | [z], e => have := (List.cons.inj e).1; have e2 := (List.cons.inj (List.cons.inj e).2).1; subst this; cases e2; exact hp (by simp)
      | z :: z' :: x, e => simp [scope] at e)).2 rfl).2 (by decide) |>.1 xx ⟨[(nsB, xx)], [], rfl, by decide⟩
    unfold seenQ see gave; rw [a, b 1 (by decide) "[]"]; rfl
  · obtain ⟨a, b⟩ := ((h 9 _ 0 1 2 3 [[(nsA, xx)], [(nsA, yy)]] [] [] false (cs "{u1}t") none (tgt_ok _ _ _ _) (by decide) (by decide) (by decide) (by decide) (.inl rfl)).2 nsA (cs "t") (.inr ⟨rfl, .inl ⟨rfl, by decide⟩⟩)).1 yy ⟨[], [(nsA, xx)], rfl, by simp, by simp⟩
    unfold seenQ see gave; rw [a, b 1 (by decide) "[]"]; rfl
  · obtain ⟨a, b⟩ := ((h 9 _ 0 1 2 3 [[(cs "a}b", xx)]] [] [] false (cs "{a}b}c") none (tgt_ok _ _ _ _) (by decide) (by decide) (by decide) (by decide) (.inl rfl)).2 (cs "a}b") (cs "c") (.inr ⟨rfl, .inl ⟨rfl, by decide⟩⟩)).1 xx ⟨[], [], rfl, by simp, by simp⟩
    unfold seenQ see gave; rw [a, b 1 (by decide) "[]"]; rfl
  · obtain ⟨a, b⟩ := (((h 9 _ 0 1 2 3 [[]] [] [] true (cs "{u1}t") none (tgt_ok _ _ _ _) (by decide) (by decide) (by decide) (by decide) (.inl rfl)).2 nsA (cs "t") (.inr ⟨rfl, .inl ⟨rfl, by decide⟩⟩)).2 (by rintro ⟨p, x, y, e, _⟩; simp [scope] at e)).1 rfl |>.2 (by simp)
    unfold seenQ see gave; rw [a, b 1 (by decide) "[]"]; rfl
def Wq2 (t : Tbl) (nu : String → List V → Mv Int := qnN) : World St V := vY (also t (also qnT base)) qnE [] nu attrV twoOf
/-- The hidden prefixes are not noted; the outermost declaration first; the namespace up to the first brace; a prefix from the input is not declared; the count begins with 1 -/
theorem qn_wrong : ¬QnameLaw (Et.c14nQname (Wq2 fun n a => match n, a with | "_.add(_)", _ => some (pure .none) | _, _ => none)) ∧
    ¬QnameLaw (Et.c14nQname (Wq2 fun n a => match n, a with | "_._iter_namespaces(_)", [_, .obj k] => some (withL k fun l => pure (.lst (flatV l.reverse))) | _, _ => none)) ∧
    ¬QnameLaw (Et.c14nQname (Wq2 fun n a => match n, a with | "_.rsplit(_, _)", [.str t, _, _] => some (pure (.tup [.str (t.takeWhile (· != 125)), .str ((t.dropWhile (· != 125)).drop 1)])) | _, _ => none)) ∧
    ¬QnameLaw (Et.c14nQname (Wq2 fun n a => match n, a with | "_.append(_)", _ => some (pure .none) | _, _ => none)) ∧
    ¬QnameLaw (Et.c14nQname (Wq2 (fun _ _ => none) fun n a => do return (← qnN n a) + 1)) :=
  ⟨fun h => no (qn_at h).1, fun h => no (qn_at h).2.1, fun h => no (qn_at h).2.2.1, fun h => no (qn_at h).1, fun h => no (qn_at h).2.2.2⟩

/-- No element of the output declares one prefix twice, if none does before the call and no element of the input does. XML forbids two attributes of one name, here `xmlns:x`. -/
def QnameOnce : Prop := ∀ (fu : Nat) (s : St) (k d n m : Nat) (D N D' : List Ns) (M : Ns) (q : T), Tgt k d n m D N M false s → k ≠ d → D ≠ [] → D.flatten.length < fu → N.flatten.length < fu → (∀ l ∈ D ++ N, (l.map (·.2)).Nodup) →
  (Et.c14nQname Wqn fu (.obj k, .str q, none) s).2.heap d "[]" = some (frV D') → ∀ l ∈ D', (l.map (·.2)).Nodup
/-- In `<a xmlns:y="u1"><r xmlns:x="u1"><x:b xmlns:x="u2"><y:c x:k="1"/></x:b></r></a>`, when `x:k` is written: the tag `y:c` has already got the prefix x -/
theorem qnameOnce_refuted : ¬QnameOnce := fun h => by
  let D : List Ns := [[], [], [(nsB, xx)], [(nsA, xx)]]
  let N : List Ns := [[(nsA, yy)], [(nsA, xx)], [(nsB, xx)], []]
  have r := qnameReal_proven 9 (tgtSt D N [] false) 0 1 2 3 D N [] false (cs "{u2}k") none (tgt_ok _ _ _ _) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
  obtain ⟨a, b⟩ := ((((r.2 nsB (cs "k") (.inr ⟨rfl, .inl ⟨rfl, by decide⟩⟩)).2 (by
      rintro ⟨p, x, y, e, hp, _⟩
      match x, e with
      | [], e => exact absurd (show nsA = nsB from congrArg Prod.fst (List.cons.inj e).1) (by decide)
      | [z], e => have := (List.cons.inj e).1; have e2 := (List.cons.inj (List.cons.inj e).2).1; subst this; cases e2; exact hp (by simp)
      | z :: z' :: x, e => simp [scope, D] at e)).2 rfl).2 (by decide)).1 xx ⟨[], [(nsA, xx), (nsA, yy)], rfl, by simp⟩
  have := h 9 (tgtSt D N [] false) 0 1 2 3 D N (declD D nsB xx) [] (cs "{u2}k") (tgt_ok _ _ _ _) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [b 1 (by decide) "[]"]; rfl) [(nsA, xx), (nsB, xx)] (by decide)
  exact absurd this (by decide)
end PyLean.TextLibs.Rt
