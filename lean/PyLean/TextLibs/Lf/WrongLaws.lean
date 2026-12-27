import PyLean.TextLibs.Lf.CfgLaw
import PyLean.TextLibs.Lf.FullLaw
import PyLean.TextLibs.Lf.WrongDefs

/-! What the laws of the configuration exclude: each law is stated for any function in the place of the mirrored one, proved for that one and refuted for others. -/

namespace PyLean.TextLibs.Lf

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs bind_run pure_run)

/-! ### Paths -/

/-- The law for any other way to go from the characters, the configuration and the path to a result -/
def PathLawOf (g : Chars → J → Nat → T → Except Y Y × Unit) : Prop := ∀ (C : Chars) (c : J) (a w b : T) (l : List Seg) (n : Nat), a.all C.space = true → w ≠ [] → w.all C.word = true → b.all C.space = true → (∀ g ∈ l, g.ok C) → l.length < n →
  g C c n (a ++ (w ++ (b ++ render l))) = ofE .j (match c.at (.str w) with | .ok d => J.walk (J.step C) d l | .error e => .error e) ()
theorem pathLawOf_right : PathLawOf fun C c n t => cfgConvert (cfgW C c) n (.self, .str t) () := pathLaw_proven
private def isLeaf (n : Nat) (r : Except Y Y × Unit) : Bool := match r.1 with | .ok (.j (.other m)) => m == n | _ => false
/-- Only the first word is looked at. -/
theorem lfPath_wrong1 : ¬PathLawOf fun C c _ t => firstWord (cfgW C c) (.self, .str t) () := fun H =>
  absurd (congrArg (isLeaf 7) (H ascii (.dict [(.str [97], .dict [(.str [98], .other 7)])]) [] [97] [] [.dot [] [98] []] 5 (by decide) (by decide) (by decide) (by decide) (by simp [Seg.ok, ascii]) (by decide))) (by decide)
/-- A number in brackets is taken for a text. -/
theorem lfPath_wrong2 : ¬PathLawOf fun C c n t => cfgConvert (cfgW { C with digits := fun _ => false } c) n (.self, .str t) () := fun H =>
  absurd (congrArg (isLeaf 7) (H ascii (.dict [(.str [97], .list [.other 7])]) [] [97] [] [.br [48] []] 5 (by decide) (by decide) (by decide) (by decide) (by simp [Seg.ok]) (by decide))) (by decide)

/-! ### The full configuration -/

/-- The law for any other way from the configuration and the state to the new state -/
def FullLawOf (g : Conf → S → S) : Prop := ∀ (P : Conf) (s : S), P.handlers = [] → s.ch = [] → s.names.Nodup → (∀ p q, p ≠ [] → p ++ 46 :: q ∈ s.names → p ∈ s.names) → (∀ t ∈ P.loggers, t ≠ []) →
  (∀ t, t ∈ (g P s).names ↔ t ∈ s.names ∨ t ∈ P.loggers) ∧ (∀ t ∈ P.loggers, ((g P s).ls t).off = false) ∧
  ∀ t ∈ s.names, t ∉ P.loggers → ((∃ p ∈ P.loggers, ∃ q, t = p ++ 46 :: q) → (g P s).ls t = if (s.ls t).ph then s.ls t else { s.ls t with level := 0, hs := [], prop := true }) ∧
    ((¬∃ p ∈ P.loggers, ∃ q, t = p ++ 46 :: q) → (g P s).ls t = { s.ls t with off := P.disable })
theorem fullLawOf_right : FullLawOf fun P s => s.done P := fun P s a b c d e => by
  obtain ⟨s', h, x⟩ := fullLaw_proven P (P.loggers.length + s.names.length + 1) s a b c d e (by omega) (by omega)
  rw [full_run P _ s a (by omega) (by omega)] at h
  have : s.done P = s' := congrArg Prod.snd h
  subst this; exact x
private def P1 : Conf := ⟨[], fun _ => {}, [[97]], fun _ => {}, false, true, fun _ l => l⟩
private def s1 : S := { names := [[97], [97, 46, 98]], ls := fun _ => {} }
private theorem closed1 : ∀ p q, p ≠ [] → p ++ 46 :: q ∈ s1.names → p ∈ s1.names := by
  intro p q hp h
  simp only [s1, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with h | h
  · cases p with
    | nil => exact absurd rfl hp
    | cons x p => simp at h
  · match p, hp, h with
    | [x], _, h => simp at h; simp [h.1]
    | [x, y], _, h => simp at h
    | x :: y :: z :: p, _, h => simp at h
/-- The loggers below a named one are disabled too. -/
theorem lfFull_wrong1 : ¬FullLawOf fun P s => { s with names := s.names ++ P.loggers.filter (· ∉ s.names), ls := fun t => { s.ls t with off := decide (t ∉ P.loggers) && P.disable } } := fun H =>
  absurd (congrArg Log.off (((H P1 s1 rfl rfl (by decide) closed1 (by decide)).2.2 [97, 46, 98] (by decide) (by decide)).1 ⟨[97], by decide, [98], rfl⟩)) (by decide)
/-- The names are taken after the loggers of the configuration are made, so that these are disabled with the rest. -/
theorem lfFull_wrong2 : ¬FullLawOf fun P s => { s with names := s.names ++ P.loggers.filter (· ∉ s.names), ls := fun t => { s.ls t with off := P.disable } } := fun H =>
  absurd ((H P1 s1 rfl rfl (by decide) closed1 (by decide)).2.1 [97] (by decide)) (by decide)
/-- The others are left as they are. -/
theorem lfFull_wrong3 : ¬FullLawOf fun P s => { s with names := s.names ++ P.loggers.filter (· ∉ s.names), ls := fun t => { s.ls t with off := decide (t ∉ P.loggers) && (s.ls t).off } } := fun H =>
  absurd (congrArg Log.off (((H { P1 with loggers := [] } s1 rfl rfl (by decide) closed1 (by decide)).2.2 [97] (by decide) (by decide)).2 (by simp [P1]))) (by decide)

/-! ### The incremental configuration -/

/-- The part of the law that is about loggers, for any other way from the configuration and the state to the new state -/
def IncrementalLawOf (g : Conf → S → S) : Prop := ∀ (P : Conf) (s : S), (∀ t ∈ P.handlers, t ∈ s.hnames) →
  (∀ t, (g P s).hlev t = if t ∈ P.handlers then (match (P.handler t).level with | some i => if i = 0 then s.hlev t else i | Option.none => s.hlev t) else s.hlev t) ∧
  ∀ t, (g P s).ls t = if t ∈ P.loggers then { s.old t with level := (P.logger t).level.getD (s.old t).level, prop := (P.logger t).prop.getD (s.old t).prop, off := false } else s.ls t
theorem incrementalLawOf_right : IncrementalLawOf fun P s => { P.loggers.foldl (S.inc P) (P.handlers.foldl (S.lev P) s) with it := [] } := fun P s h => by
  obtain ⟨s', e, _, a, _, b⟩ := incrementalLaw_proven P (P.handlers.length + P.loggers.length + 1) s h (by omega) (by omega)
  rw [incremental_run P _ s h (by omega) (by omega)] at e
  have : ({ P.loggers.foldl (S.inc P) (P.handlers.foldl (S.lev P) s) with it := [] } : S) = s' := congrArg Prod.snd e
  subst this; exact ⟨a, b⟩
/-- A disabled logger stays disabled. -/
theorem lfIncremental_wrong1 : ¬IncrementalLawOf fun P s => { s with hlev := fun t => if t ∈ P.handlers then (match (P.handler t).level with | some i => if i = 0 then s.hlev t else i | Option.none => s.hlev t) else s.hlev t, ls := fun t => if t ∈ P.loggers then { s.old t with level := (P.logger t).level.getD (s.old t).level, prop := (P.logger t).prop.getD (s.old t).prop } else s.ls t } := fun H =>
  absurd (congrArg Log.off ((H P1 { s1 with ls := fun _ => { off := true } } (by decide)).2 [97])) (by decide)
/-- The old handlers of a named logger are removed, as in a full configuration. -/
theorem lfIncremental_wrong2 : ¬IncrementalLawOf fun P s => { s with hlev := fun t => if t ∈ P.handlers then (match (P.handler t).level with | some i => if i = 0 then s.hlev t else i | Option.none => s.hlev t) else s.hlev t, ls := fun t => if t ∈ P.loggers then { s.old t with level := (P.logger t).level.getD (s.old t).level, prop := (P.logger t).prop.getD (s.old t).prop, off := false, hs := [] } else s.ls t } := fun H =>
  absurd (congrArg Log.hs ((H P1 { s1 with ls := fun _ => { hs := [3] } } (by decide)).2 [97])) (by decide)
/-- A level of 0 is given to a handler too. -/
theorem lfIncremental_wrong3 : ¬IncrementalLawOf fun P s => { s with hlev := fun t => if t ∈ P.handlers then (P.handler t).level.getD (s.hlev t) else s.hlev t, ls := fun t => if t ∈ P.loggers then { s.old t with level := (P.logger t).level.getD (s.old t).level, prop := (P.logger t).prop.getD (s.old t).prop, off := false } else s.ls t } := fun H =>
  absurd ((H { P1 with handlers := [[104]], handler := fun _ => { level := some 0 } } { s1 with hnames := [[104]], hlev := fun _ => 10 } (by decide)).1 [104]) (by decide)
end PyLean.TextLibs.Lf
