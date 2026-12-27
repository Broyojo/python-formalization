import PyLean.TextLibs.Ck.Load
import PyLean.TextLibs.Gp.Prefix

/-! The bodies of `_quote`, `_unquote` and `_has_control_character` on a `str`, with the real regular expressions and the real `str` methods. -/

namespace PyLean.TextLibs.Ck

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp Rx
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

def txtCall (f : V) (l : List V) : JM St V V :=
  match f, l with
  | .glob "_is_legal_key", [.str t] => pure (.bool (isLegalKey t))
  | .glob "_control_character_re.search", [.str t] => pure (.bool (ctlSearch t))
  | .glob "str", [.str t] => pure (.str t)
  | .glob "len", [.str t] => pure (.int t.length)
  | .glob "_unquote_sub", [.glob "_unquote_replace", .str t] => pure (.str (subT t.length t))
  | _, _ => ck.call f l

/-- The real operations; the match objects that are only tested are their truth. -/
def txtW : XWorld St V := { ck with
  call := txtCall
  op := fun o l => match o, l with
    | .meth "translate", [.str t, .glob "_Translator"] => pure (.str (t.flatMap transCh))
    | _, _ => ckOp o l }

theorem txt_ne (a b : PStr) (s : St) : cmpB txtW "!=" (.str a) (.str b) s = (.ok (decide (a ≠ b)), s) := by
  show ((.ok (decide (V.str a ≠ V.str b)), s) : Out St V Bool) = _
  simp [V.str.injEq]

theorem quote_txt (t : PStr) (s : St) : quoteP txtW (.str t) s = (.ok (.str (quoteT t)), s) := by
  have q1 : g txtW "_is_legal_key" [.str t] s = (.ok (.bool (isLegalKey t)), s) := rfl
  have q2 (b : Bool) : txtW.truth (.bool b) s = (.ok b, s) := rfl
  have q0 : txtW.isNone (.str t) = false := rfl
  simp only [quoteP, q0, Bool.false_eq_true, ite_false, bind_run, q1, q2]
  unfold quoteT
  cases isLegalKey t <;> rfl

theorem unquote_txt (t : PStr) (hb : (t.length : Int) ≤ ssizeMax) (s : St) : unquoteP txtW (.str t) s = (.ok (.str (unquoteT t)), s) := by
  have q0 : txtW.isNone (.str t) = false := rfl
  have q1 : g txtW "len" [.str t] s = (.ok (.int t.length), s) := rfl
  have q2 : cmpB txtW "<" (.int t.length) (txtW.int 2) s = (.ok (decide ((t.length : Int) < 2)), s) := rfl
  simp only [unquoteP, q0, Bool.false_eq_true, ite_false, bind_run, q1, q2]
  unfold unquoteT
  by_cases h : t.length < 2
  · have : decide ((t.length : Int) < 2) = true := by simp; omega
    simp only [this, h, ite_true]; rfl
  · have h' : decide ((t.length : Int) < 2) = false := by simp; omega
    simp only [h', h, Bool.false_eq_true, ite_false]
    have hlen : (t.map fun c => V.str [c]).length = t.length := by simp
    have e0 : txtW.int = V.int := rfl
    have e1 : txtW.str = V.str := rfl
    have i0 (s : St) : txtW.op .item [.str t, .int 0] s = (.ok (.str [t[0]'(by omega)]), s) := by
      show itemAt (t.map fun c => .str [c]) ((0 : Nat) : Int) "string" s = _
      rw [itemAt_ok _ 0 (by omega) (by omega)]; simp
    have i1 (s : St) : txtW.op .item [.str t, .int (-1)] s = (.ok (.str [t[t.length - 1]'(by omega)]), s) := by
      show itemAt (t.map fun c => .str [c]) (-1) "string" s = _
      have hbig : tooBig (-1) = false := by decide
      have hk : (-1 : Int) + (t.map fun c => V.str [c]).length = ((t.length - 1 : Nat) : Int) := by rw [hlen]; omega
      simp only [itemAt, hbig, Bool.false_eq_true, ite_false, show (-1 : Int) < 0 by decide, ite_true, hk]
      have : ¬(((t.length - 1 : Nat) : Int) < 0) := by omega
      simp [this, List.getElem?_eq_getElem (show t.length - 1 < t.length by omega), pure_run]
    have hd : t.head? = some (t[0]'(by omega)) := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    have hl : t.getLast? = some (t[t.length - 1]'(by omega)) := by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    have sl (s : St) : txtW.op .slice [.str t, .int 1, .int (-1)] s = (.ok (.str ((t.drop 1).dropLast)), s) := by
      show ((.ok (.str (pySlice t 1 (-1))), s) : Out St V V) = _
      have b1 : sliceBound t.length 1 = 1 := by simp [sliceBound]; omega
      have b2 : sliceBound t.length (-1) = t.length - 1 := by simp [sliceBound]; omega
      have : pySlice t 1 (-1) = (t.drop 1).dropLast := by
        simp only [pySlice, b1, b2, List.dropLast_eq_take, List.length_drop]
      rw [this]
    have fin (u : PStr) (s : St) : g txtW "_unquote_sub" [txtW.glob "_unquote_replace", .str u] s = (.ok (.str (subT u.length u)), s) := rfl
    simp only [bind_run, e0, e1, i0, i1, txt_ne, hd, hl]
    by_cases h1 : t[0]'(by omega) = 34
    · by_cases h2 : t[t.length - 1]'(by omega) = 34
      · simp [h1, h2, bind_run, i1, e1, txt_ne, sl, fin, pure_run]
      · simp [h1, h2, bind_run, i1, e1, txt_ne, pure_run]
    · simp [h1, bind_run, pure_run]

/-- For every `str` `t` (no longer than `PY_SSIZE_T_MAX`, as its quoted form, an invariant): `_quote(t)` gives a `str` `q` from which
`_unquote` gives `t` back. `q` is `t` itself if `t` is a legal key, one or more letters, digits and characters of
``!#$%&'*+-.^_`|~:``; else it begins and ends with `"`. No control character, `;`, `,` or character from U+0080 to U+00FF is in `q`. -/
def QuoteLaw : Prop :=
  ∀ (t : PStr) (s : St), ∃ q : PStr, quoteP txtW (.str t) s = (.ok (.str q), s) ∧ ((q.length : Int) ≤ ssizeMax → unquoteP txtW (.str q) s = (.ok (.str t), s)) ∧
    ((t ≠ [] ∧ ∀ c ∈ t, legalCh c = true) → q = t) ∧ (¬(t ≠ [] ∧ ∀ c ∈ t, legalCh c = true) → ∃ u, q = [34] ++ u ++ [34]) ∧
    ∀ c ∈ q, ¬(c < 32 ∨ c = 127) ∧ c ≠ 59 ∧ c ≠ 44 ∧ ¬(128 ≤ c ∧ c < 256)

theorem quoteLaw_proven : QuoteLaw := by
  intro t s
  refine ⟨quoteT t, quote_txt t s, fun h => by rw [unquote_txt _ h, unquote_quote], fun h => ?_, fun h => ?_, quote_chars t⟩
  · unfold quoteT; rw [if_pos ((legal_iff t).2 h)]
  · unfold quoteT; rw [if_neg (fun e => h ((legal_iff t).1 e))]; exact ⟨_, rfl⟩

/-- `_has_control_character(*val)` for `str` values: True exactly if one of them has a character below U+0020, or U+007F. -/
def ControlLaw : Prop :=
  ∀ (l : List PStr) (s : St), hasCtlP txtW (l.map .str) s = (.ok (.bool (l.any fun t => t.any fun c => c < 32 || c == 127)), s)

theorem controlLaw_proven : ControlLaw := by
  intro l s
  have key : ∀ t : PStr, ctlSearch t = t.any fun c => c < 32 || c == 127 := by
    intro t; rw [Bool.eq_iff_iff, ctl_iff_any]; simp
  have go : ∀ (l : List PStr), ctlGo txtW (l.map .str) s = (.ok (l.any ctlSearch), s) := by
    intro l; induction l with
    | nil => rfl
    | cons t l ih =>
      have q : inGen txtW (do g txtW "_control_character_re.search" [← g txtW "str" [.str t]]) s = (.ok (.bool (ctlSearch t)), s) := rfl
      have q2 (b : Bool) : txtW.truth (.bool b) s = (.ok b, s) := rfl
      simp only [List.map_cons, ctlGo, bind_run, q, q2, List.any_cons]
      cases ctlSearch t with
      | true => rfl
      | false => simpa using ih
  simp only [hasCtlP, bind_run, go, pure_run, ← key]; rfl

end PyLean.TextLibs.Ck
