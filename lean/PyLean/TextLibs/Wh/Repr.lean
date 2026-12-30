import PyLean.TextLibs.Wh.Simple

/-! Lib/wsgiref/validate.py, CPython 3.15.2: what its messages need. `repr` of a tuple, a list or a dict asks its members in turn, to any depth. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- A whole value, or what is behind the first member: of a tuple or list with this end, or of a dict -/
inductive Part | whole | tail (e : T) | pairs
def repW : Part → V → M T
  | .tail e, .cons a l => do let t ← repW .whole a; let u ← repW (.tail e) l; return cs ", " ++ (t ++ u)
  | .tail e, _ => return e
  | .pairs, .cons (.cons a (.cons b _)) l => do let t ← repW .whole a; let u ← repW .whole b; let r ← repW .pairs l; return cs ", " ++ (t ++ (cs ": " ++ (u ++ r)))
  | .pairs, _ => return cs "}"
  | .whole, .nil => return cs "()"
  | .whole, .cons a .nil => do let t ← repW .whole a; return cs "(" ++ (t ++ cs ",)")
  | .whole, .cons a l => do let t ← repW .whole a; let u ← repW (.tail (cs ")")) l; return cs "(" ++ (t ++ u)
  | .whole, .dict (.dict .nil) => return cs "[]"
  | .whole, .dict (.dict (.cons a l)) => do let t ← repW .whole a; let u ← repW (.tail (cs "]")) l; return cs "[" ++ (t ++ u)
  | .whole, .dict .nil => return cs "{}"
  | .whole, .dict (.cons (.cons a (.cons b _)) l) => do let t ← repW .whole a; let u ← repW .whole b; let r ← repW .pairs l; return cs "{" ++ (t ++ (cs ": " ++ (u ++ r)))
  | .whole, v => reprB v
def RepW {β : Type} (w : World) (y : R β) : Part → V → S → (T → S → Prop) → Prop
  | .tail e, .cons a l, s, K => RepW w y .whole a s fun t s => RepW w y (.tail e) l s fun u s => K (cs ", " ++ (t ++ u)) s
  | .tail e, _, s, K => K e s
  | .pairs, .cons (.cons a (.cons b _)) l, s, K => RepW w y .whole a s fun t s => RepW w y .whole b s fun u s => RepW w y .pairs l s fun r s => K (cs ", " ++ (t ++ (cs ": " ++ (u ++ r)))) s
  | .pairs, _, s, K => K (cs "}") s
  | .whole, .nil, s, K => K (cs "()") s
  | .whole, .cons a .nil, s, K => RepW w y .whole a s fun t s => K (cs "(" ++ (t ++ cs ",)")) s
  | .whole, .cons a l, s, K => RepW w y .whole a s fun t s => RepW w y (.tail (cs ")")) l s fun u s => K (cs "(" ++ (t ++ u)) s
  | .whole, .dict (.dict .nil), s, K => K (cs "[]") s
  | .whole, .dict (.dict (.cons a l)), s, K => RepW w y .whole a s fun t s => RepW w y (.tail (cs "]")) l s fun u s => K (cs "[" ++ (t ++ u)) s
  | .whole, .dict .nil, s, K => K (cs "{}") s
  | .whole, .dict (.cons (.cons a (.cons b _)) l), s, K => RepW w y .whole a s fun t s => RepW w y .whole b s fun u s => RepW w y .pairs l s fun r s => K (cs "{" ++ (t ++ (cs ": " ++ (u ++ r)))) s
  | .whole, v, s, K => ReprB v w s y K
theorem repW_iff {β : Type} {w : World} {y : R β} : ∀ {p v s K} {k : T → S → R β}, (∀ v s, K v s ↔ y = k v s) → (RepW w y p v s K ↔ y = Then (repW p v w s) k) := by
  intro p v; fun_induction repW p v <;> intro s K k h <;> simp only [RepW, bind_run, then_then, pure_run, then_ok] <;>
    first
      | exact h _ _
      | exact reprB_iff h
      | (rename_i a b c; exact a fun _ _ => b fun _ _ => c fun _ _ => h _ _)
      | (rename_i a b; exact a fun _ _ => b fun _ _ => h _ _)
      | (rename_i a; exact a fun _ _ => h _ _)
      | skip
/-- `repr(v)` -/
abbrev repA (v : V) : M T := repW .whole v
/-- `str(v)` -/
def strW (v : V) : M T := if isTuple v = true ∨ kindName v = cs "list" ∨ kindName v = cs "dict" then repW .whole v else strB v
def StrW {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (isTuple v = true ∨ kindName v = cs "list" ∨ kindName v = cs "dict" → RepW w y .whole v s K) ∧ (¬(isTuple v = true ∨ kindName v = cs "list" ∨ kindName v = cs "dict") → StrB v w s y K)
theorem strW_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : StrW v w s y K ↔ y = Then (strW v w s) k := by unfold StrW strW; rw [ite_run, then_ite]; exact if_iff (repW_iff h) (strB_iff h)
/-- `'%r' % v` or `'%s' % v`: the members of a tuple, also of a subclass, are the arguments, and one is needed. -/
def pct (f : V → M T) (k : Kinds) (v : V) : M T := match (k.see v).members with
  | none => f v
  | some [] => raise (typeX (cs "not enough arguments for format string (got 0)"))
  | some (a :: l) => do let t ← f a; if l = [] then return t else raise (typeX (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num (l.length + 1) ++ cs ")")))
def Pct {β : Type} (F : V → S → (T → S → Prop) → Prop) (k : Kinds) (v : V) (s : S) (y : R β) (K : T → S → Prop) : Prop := ((k.see v).members = none → F v s K) ∧ ((k.see v).members = some [] → y = (.error (typeX (cs "not enough arguments for format string (got 0)")), s)) ∧
  ∀ a l, (k.see v).members = some (a :: l) → F a s fun t s => (l = [] → K t s) ∧ (¬l = [] → y = (.error (typeX (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num (l.length + 1) ++ cs ")"))), s))
theorem pct_iff {β : Type} {F : V → S → (T → S → Prop) → Prop} {f : V → M T} {q v w s} {y : R β} {K} {k : T → S → R β} (g : ∀ {v s K} {k : T → S → R β}, (∀ v s, K v s ↔ y = k v s) → (F v s K ↔ y = Then (f v w s) k)) (h : ∀ v s, K v s ↔ y = k v s) : Pct F q v s y K ↔ y = Then (pct f q v w s) k := by
  unfold Pct pct; rcases (q.see v).members with _ | _ | ⟨a, l⟩
  · exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun e => (by cases e), fun _ _ e => by cases e⟩⟩ (g h)
  · exact ⟨fun g => g.2.1 rfl, fun g => ⟨fun e => (by cases e), fun _ => g, fun _ _ e => by cases e⟩⟩
  · refine Iff.trans ⟨fun g => g.2.2 a l rfl, fun g => ⟨fun e => (by cases e), fun e => (by cases e), fun _ _ e => by cases e; exact g⟩⟩ ?_
    dsimp only; rw [bind_run, then_then]; exact g fun _ _ => by rw [ite_run, then_ite]; exact if_iff (h _ _) Iff.rfl
/-- `repr(type(v))` -/
def typeR (k : Kinds) (v : V) : T := cs "<class '" ++ (k.fullOf v ++ cs "'>")
/-- `hasattr(v, n)`: what is no object has no such attribute. -/
def hasA (v : V) (n : String) : M Bool := if isObj v = true then hasM v n else return false
def HasA {β : Type} (v : V) (n : String) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj v = true → Ut.Has v n w s y K) ∧ (¬isObj v = true → K false s)
theorem hasA_iff {β : Type} {v n w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : HasA v n w s y K ↔ y = Then (hasA v n w s) k := by unfold HasA hasA; rw [ite_run, then_ite]; exact if_iff (has_iff h) (h _ _)
/-- `type(v) is bytes` -/
def isB (v : V) : Bool := (bytesIn v).isSome
theorem isB_iff {v : V} : (∃ t, v = bytesV t) ↔ isB v = true := by unfold isB; rw [Option.isSome_iff_exists]; exact exists_congr fun _ => bytesIn_some.symm
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
