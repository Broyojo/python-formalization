import PyLean.TextLibs.Pp.PrintersSpec
import PyLean.TextLibs.Pp.Model

/-! Room for the brackets that a printer writes behind what it encloses. -/

namespace PyLean.TextLibs.Pp

open PyLean PyLean.CoreLibs.Cli

section
variable {U O : Type} (col : U → Int) (w : Int)

/-- `_expand` is false, `_width` is `w`, and the current line leaves `n` characters of it. -/
def Leaves (n : Int) (s : PS U O) : Prop := s.expand = false ∧ s.width = w ∧ col s.u ≤ w - n
/-- A method that ends, ends in a line that leaves the allowance. -/
def Fits (f : O → Pos O → M U O Unit) : Prop := ∀ o p s s', f o p s = (.ok (), s') → Leaves col w p.allowance s'
/-- `write` of a text on one line moves the end of the line by its length, and changes neither `_width` nor `_expand`. -/
def Moves (W : World2 U O) : Prop := ∀ st t s s', W.write st (W.str t) s = (.ok (), s') → s'.expand = s.expand ∧ s'.width = s.width ∧ col s'.u = col s.u + t.length

theorem then_inv {α β : Type} {m : Out PyExc (PS U O) α} {R : Out PyExc (PS U O) β} {k : α → PS U O → Prop} (h : Then m R k) {b : β} (hR : R.1 = .ok b) : ∃ a s, m = (.ok a, s) ∧ k a s := by
  obtain ⟨m1, m2⟩ := m
  cases m1 with
  | ok a => exact ⟨a, m2, rfl, (then_ok a m2 R k).1 h⟩
  | error e => rw [then_error] at h; subst h; cases hR

variable {col w} {W : World2 U O} {S : Meths2 U O}
theorem tail_wr (hw : Moves col W) {f : O → Pos O → M U O Unit} (hf : Fits col w f) {o st : O} {p : Pos O} {e : T} {n : Int} {s s' : PS U O} (hn : p.allowance = n + e.length)
    (h : Then (f o p s) (.ok (), s') fun _ s => Wr W st e s (.ok (), s') fun s => Ret (.ok (), s') () s) : Leaves col w n s' := by
  obtain ⟨_, s1, h1, h⟩ := then_inv h rfl
  obtain ⟨_, s2, h2, h⟩ := then_inv h rfl
  obtain ⟨a, b, c⟩ := hf _ _ _ _ h1
  obtain ⟨a', b', c'⟩ := hw _ _ _ _ h2
  have e : s' = s2 := by simpa [Ret] using h
  subst e
  exact ⟨by rw [a', a], by rw [b', b], by omega⟩
theorem tail_end (hw : Moves col W) (hb : S.blockEnd = blockEnd) {f : O → Pos O → M U O Unit} (hf : Fits col w f) {o st : O} {p : Pos O} {e : T} {i n : Int} {s s' : PS U O}
    (hn : p.allowance = n + e.length) (h : Then (f o p s) (.ok (), s') fun _ s => End W S st e i s (.ok (), s') fun s => Ret (.ok (), s') () s) : Leaves col w n s' := by
  refine tail_wr (W := W) (o := o) (st := st) hw hf (e := e) (s := s) hn ?_
  obtain ⟨_, s1, h1, h⟩ := then_inv h rfl
  rw [h1]
  refine (then_ok _ _ _ _).2 ?_
  have ex := (hf _ _ _ _ h1).1
  have : blockEnd e i s1 = (.ok e, s1) := by
    have := (blockEnd_only (U := U) (O := O) (e, i) s1 (.ok e, s1)).1
    refine (this ?_).symm
    simp [BlockSteps, ex, Ret]
  unfold End at h
  rw [hb, this, then_ok] at h
  exact h
end

/-- An object is not empty. -/
def Full {U O : Type} (W : World2 U O) : Prop := ∀ o s s', W.len o s ≠ (.ok 0, s')
/-- For every world, `_width` and measure of the current line, without `_expand`, for objects that are not empty: if the methods that print what is
enclosed leave the allowance that they are given, each of these printers leaves its own, with its closing brackets. -/
def RoomLaw : Prop := ∀ (U O : Type) (W : World2 U O) (S : Meths2 U O) (col : U → Int) (w : Int), Moves col W → Full W → S.blockEnd = blockEnd →
  Fits col w S.formatItems → Fits col w S.dictItems → (∀ n, Fits col w fun o p => S.formatChild o p n) → Fits col w S.pprintDict →
  Fits col w (dictP W S) ∧ Fits col w (frozendictP W S) ∧ Fits col w (orderedP W S) ∧ Fits col w (viewP W S) ∧ Fits col w (listP W S) ∧ Fits col w (tupleP W S) ∧
  Fits col w (setP' W S) ∧ Fits col w (proxyP W S) ∧ Fits col w (defaultP W S) ∧ Fits col w (counterP W S) ∧
  ((∀ o s m s', W.attr "maxlen" o s = (.ok m, s') → W.isNone m = true) → Fits col w (dequeP W S))

set_option hygiene false in
macro "room" : tactic => `(tactic| repeat first
  | exact tail_end hw hb h1 rfl h
  | exact tail_end hw hb h2 rfl h
  | exact tail_end hw hb h4 rfl h
  | exact tail_wr hw (h3 _) rfl h
  | exact tail_wr hw h4 rfl h
  | obtain ⟨_, _, _, h⟩ := then_inv h rfl
  | split at h)

theorem roomLaw_proven : RoomLaw := by
  intro U O W S col w hw hl hb h1 h2 h3 h4
  have key : ∀ {St : O × Pos O → PS U O → Res U O Unit → Prop} {f : O → Pos O → M U O Unit}, Only St (fun x => f x.1 x.2) →
      (∀ o p s s', St (o, p) s (.ok (), s') → Leaves col w p.allowance s') → Fits col w f := fun ho h o p s s' e => h o p s s' ((ho (o, p) s _).2 e.symm)
  have full : ∀ {o st : O} {s s' : PS U O} {k : PS U O → Prop} {P : Prop}, Unless W o st s (.ok (), s') k → (∀ s, k s → P) → P := fun h hk => by
    obtain ⟨n, s1, e, h⟩ := then_inv h rfl
    split at h
    · rename_i h0; subst h0; exact absurd e (hl _ _ _)
    · exact hk _ h
  refine ⟨key (dictP_only W S) ?_, key (frozendictP_only W S) ?_, key (orderedP_only W S) ?_, key (viewP_only W S) ?_, key (listP_only W S) ?_, key (tupleP_only W S) ?_,
    key (setP_only W S) ?_, key (proxyP_only W S) ?_, key (defaultP_only W S) ?_, key (counterP_only W S) ?_, fun hm => key (dequeP_only W S) ?_⟩ <;> intro o p s s' h
  · obtain ⟨_, _, _, h⟩ := then_inv h rfl
    obtain ⟨_, _, _, h⟩ := then_inv h rfl
    obtain ⟨_, _, _, h⟩ := then_inv h rfl
    obtain ⟨n, s1, e, h⟩ := then_inv h rfl
    split at h
    · rename_i h0; subst h0; exact absurd e (hl _ _ _)
    · unfold Items at h; room
  · refine full h fun s h => ?_; unfold Items at h; room
  · refine full h fun s h => ?_; room
  · obtain ⟨_, _, _, h⟩ := then_inv h rfl
    obtain ⟨_, _, _, h⟩ := then_inv h rfl
    obtain ⟨_, _, _, h⟩ := then_inv h rfl
    obtain ⟨_, _, _, h⟩ := then_inv h rfl
    obtain ⟨n, s1, e, h⟩ := then_inv h rfl
    split at h
    · rename_i h0; subst h0; exact absurd e (hl _ _ _)
    · room
  · room
  · room
  · refine full h fun s h => ?_; room
  · room
  · refine full h fun s h => ?_; room
  · refine full h fun s h => ?_; room
  · refine full h fun s h => ?_
    obtain ⟨_, _, _, h⟩ := then_inv h rfl
    obtain ⟨_, _, _, h⟩ := then_inv h rfl
    obtain ⟨_, _, _, h⟩ := then_inv h rfl
    split at h
    · obtain ⟨_, _, e, h⟩ := then_inv h rfl
      rw [if_pos (hm _ _ _ _ e)] at h; room
    · obtain ⟨_, _, _, h⟩ := then_inv h rfl
      obtain ⟨_, _, e, h⟩ := then_inv h rfl
      rw [if_pos (hm _ _ _ _ e)] at h; room

/-! ### Printers that leave none -/

/-- The state is the column. A text is an object; every object has the attributes, and all are empty. -/
def colW : World2 Int T where
  none := []
  bool := fun _ => []
  int := fun _ => []
  str := id
  isNone := fun _ => true
  id := fun _ => 0
  truth := fun _ => pure false
  toInt := fun _ => pure 0
  leZero := fun _ => pure false
  len := fun _ => pure 1
  lt := fun _ _ => pure []
  typeStr := fun _ => pure []
  typeName := fun _ => pure []
  data := fun _ => pure []
  item := fun _ _ => pure []
  stdout := pure []
  newText := pure []
  getvalue := fun _ => pure []
  write := fun _ t s => (.ok (), { s with u := s.u + t.length })
  newDict := pure []
  has := fun _ _ => pure false
  copy := fun _ => pure []
  add := fun _ _ => pure ()
  del := fun _ _ => pure ()
  dispatch := fun _ => pure none
  isDataclass := fun _ => pure false
  isType := fun _ => pure false
  paramsRepr := fun _ => pure false
  hasWrapped := fun _ => pure false
  isGenerated := fun _ => pure false
  isTypeError := fun _ => false
  clsName := fun _ => pure [68]
  attr := fun _ _ => pure []
  meth := fun _ _ => pure []
  dictItems := fun _ => pure []
  reprO := fun _ => pure []
  sorted := fun _ _ => pure []
  toList := fun _ => pure []
  toBytes := fun _ => pure []
  tuple := fun _ => []
  iter := fun _ => pure []
  next := fun _ => pure none
  unpack := fun _ => pure ([], [])
  isNamespace := fun _ => pure true
  isSet := fun _ => pure true
  isItemsView := fun _ => pure true
  fields := fun _ => pure []
  text := fun _ => pure []
  wrap := fun _ _ _ => pure []
/-- Each method ends in the last column that the allowance permits, for `_width` 20. -/
def colS : Meths2 Int T :=
  let m : T → Pos T → M Int T Unit := fun _ p s => (.ok (), { s with expand := false, width := 20, u := 20 - p.allowance })
  { repr := fun _ _ _ => pure [], format_ := m, formatItems := m, dictItems := m, nsItems := m, formatChild := fun o p _ => m o p, pprintDict := m, pprintBytes := m
    blockStart := blockStart, blockEnd := blockEnd, childIndent := childIndent, padding := fun _ => pure () }

/-- One at least of these five printers leaves its allowance, in every world, if the methods for what is enclosed do. -/
def RoomFields : Prop :=
  let holds (f : ∀ {U O : Type}, World2 U O → Meths2 U O → O → Pos O → M U O Unit) : Prop := ∀ (U O : Type) (W : World2 U O) (S : Meths2 U O) (col : U → Int) (w : Int),
    Moves col W → S.blockEnd = blockEnd → Fits col w S.nsItems → Fits col w S.formatItems → Fits col w S.format_ → Fits col w (f W S)
  holds (fun W S => namespaceP W S) ∨ holds (fun W S => dataclassP W S) ∨ holds (fun W S => templateP W S) ∨ holds (fun W S => interpolationP W S) ∨ holds (fun W S => abcViewP W S)
theorem roomFields_refuted : ¬RoomFields := by
  have hm : Moves (fun u : Int => u) colW := fun st t s s' h => by
    have : s' = { s with u := s.u + t.length } := by simpa [colW, eq_comm] using h
    subst this; exact ⟨rfl, rfl, rfl⟩
  have hf : Fits (fun u : Int => u) 20 (fun (_ : T) p s => (.ok (), { s with expand := false, width := 20, u := 20 - p.allowance })) := fun o p s s' h => by
    have : s' = { s with expand := false, width := 20, u := 20 - p.allowance } := by simpa [eq_comm] using h
    subst this; exact ⟨rfl, rfl, Int.le_refl _⟩
  let s : PS Int T := { depth := [], indentPer := 1, width := 20, stream := [], compact := false, expand := false, sort := [], underscore := [], pending := 0, readable := true, recursive := false, u := 0 }
  intro h
  rcases h with h | h | h | h | h <;>
  · have := (h Int T colW colS (fun u => u) 20 hm rfl hf hf hf [] ⟨[], 0, 0, [], 1⟩ s _ rfl).2.2
    revert this; decide

end PyLean.TextLibs.Pp
