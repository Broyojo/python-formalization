import PyLean.CoreLibs.ArgMod.HelpUsage2
import PyLean.CoreLibs.ArgMod.HelpSpec

/-! `HelpFormatter`, continued: the depth of the sections, and wrong functions for the colouring of `%`. -/

namespace PyLean.CoreLibs.ArgMod.Help

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem colorize_wrong :
    ¬ ColorizeRow (fun E _ p s => E.mod s p) ∧ ¬ ColorizeRow (fun E F p s => colorOf E { F with t := {} } p s) ∧ ¬ ColorizeRow (fun _ _ _ s => .ok s) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h E0 F0 []).1 (by decide +kernel)
  · exact absurd ((((h E0 FC [(cs "a", .str [98])]).2.2.2 (cs "(a)s") (by decide)).2.2 (cs "a") 4 (by decide +kernel)).2 (.str [98]) rfl) (by decide +kernel)
  · exact absurd (((h E0 F0 []).2.2.1 [])) (by decide +kernel)

section
variable {U : Type}
/-- Every section inside a section came later, and the parents and the current section are sections. -/
structure Good (s : FSt U) : Prop where
  child : ∀ (n : Nat) (x : Sec U), s.secs[n]? = some x → ∀ m, Item.sec m ∈ x.items → n < m ∧ m < s.secs.length
  parent : ∀ (n : Nat) (x : Sec U), s.secs[n]? = some x → ∀ p, x.parent = some p → p < s.secs.length
  cur : ∀ c, s.cur = some c → c < s.secs.length
theorem mapM_eq {A B : Type} (f g : A → R U B) : ∀ l : List A, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, List.mapM_cons, h a (by simp), mapM_eq f g l fun x hx => h x (by simp [hx])]
theorem depth (E : Env U) (F : Fmt) (s : FSt U) (hs : Good s) (most : Int) (k : Nat) : ∀ (k' n : Nat) (ind : Int), n < s.secs.length → s.secs.length - n ≤ k → s.secs.length - n ≤ k' →
    sectionHelp E F s.secs most k ind n = sectionHelp E F s.secs most k' ind n := by
  induction k with
  | zero => intro k' n _ h h1; omega
  | succ k ih =>
    intro k' n ind h h1 h2
    cases k' with
    | zero => omega
    | succ k' =>
      have hx : s.secs[n]? = some s.secs[n] := List.getElem?_eq_getElem h
      simp only [sectionHelp, sectionStep, hx, Option.getD_some]
      rw [mapM_eq _ _ _ fun i hi => ?_]
      cases i with
      | sec m =>
        have := hs.child n _ hx m hi
        exact ih k' m _ this.2 (by omega) (by omega)
      | _ => rfl
/-- The depth that the model allows is always enough: more of it changes nothing. -/
theorem formatHelp_depth (E : Env U) (F : Fmt) (s : FSt U) (hs : Good s) (h0 : 0 < s.secs.length) (k : Nat) (hk : s.secs.length ≤ k) :
    sectionHelp E F s.secs s.most (s.secs.length + 1) s.ind 0 = sectionHelp E F s.secs s.most k s.ind 0 := depth E F s hs _ _ k 0 _ h0 (by omega) (by omega)

theorem good_new : Good ({} : FSt U) := by
  constructor
  · intro n x h m hm; cases n with
    | zero => cases h; simp at hm
    | succ n => simp at h
  · intro n x h p hp; cases n with
    | zero => cases h; simp at hp
    | succ n => simp at h
  · intro c h; cases h; simp
theorem good_item (s : FSt U) (hs : Good s) (c : Nat) (x : Sec U) (hx : s.secs[c]? = some x) (i : Item U) (hi : ∀ m, i ≠ .sec m) (most : Int) :
    Good { s with most := most, secs := s.secs.set c { x with items := x.items ++ [i] } } := by
  constructor
  · intro n y h m hm
    simp only [List.length_set]
    rw [List.getElem?_set] at h
    split at h
    · rename_i e; subst e
      split at h
      · cases h
        rcases List.mem_append.1 hm with hm | hm
        · exact hs.child _ x hx m hm
        · simp at hm; exact absurd hm.symm (hi m)
      · cases h
    · exact hs.child n y h m hm
  · intro n y h p hp
    simp only [List.length_set]
    rw [List.getElem?_set] at h
    split at h
    · rename_i e; subst e
      split at h
      · cases h; exact hs.parent _ x hx p hp
      · cases h
    · exact hs.parent n y h p hp
  · intro d h; simp only [List.length_set]; exact hs.cur d h
theorem good_start (s : FSt U) (hs : Good s) (c : Nat) (x : Sec U) (hx : s.secs[c]? = some x) (h : Option PStr) (ind level : Int) :
    Good { ind := ind, level := level, most := s.most, secs := s.secs.set c { x with items := x.items ++ [.sec s.secs.length] } ++ [{ parent := some c, heading := h, items := [] }], cur := some s.secs.length } := by
  have hc : c < s.secs.length := (List.getElem?_eq_some_iff.1 hx).1
  have key : ∀ n y, (s.secs.set c { x with items := x.items ++ [.sec s.secs.length] } ++ [({ parent := some c, heading := h, items := [] } : Sec U)])[n]? = some y →
      (n = c ∧ y = { x with items := x.items ++ [.sec s.secs.length] }) ∨ s.secs[n]? = some y ∨ y = { parent := some c, heading := h, items := [] } := by
    intro n y hy
    rw [List.getElem?_append] at hy
    split at hy
    · rw [List.getElem?_set] at hy
      split at hy
      · rename_i e; subst e
        cases hy; exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl hy)
    · right; right
      rcases hz : n - (s.secs.set c { x with items := x.items ++ [.sec s.secs.length] }).length with _ | z
      · rw [hz] at hy; cases hy; rfl
      · rw [hz] at hy; simp at hy
  constructor
  · intro n y hy m hm
    simp only [List.length_append, List.length_set, List.length_singleton]
    rcases key n y hy with ⟨e, hy'⟩ | hy | hy
    · subst e; subst hy'
      rcases List.mem_append.1 hm with hm | hm
      · have := hs.child _ x hx m hm; omega
      · simp at hm; omega
    · have := hs.child n y hy m hm; omega
    · subst hy; simp at hm
  · intro n y hy p hp
    simp only [List.length_append, List.length_set, List.length_singleton]
    rcases key n y hy with ⟨e, hy'⟩ | hy | hy
    · subst e; subst hy'; have := hs.parent _ x hx p hp; omega
    · have := hs.parent n y hy p hp; omega
    · subst hy; cases hp; omega
  · intro d hd; cases hd; simp
/-- `end_section` too leaves a good state, whether it raises or not. -/
theorem good_end (F : Fmt) (s : FSt U) (hs : Good s) : Good (endSection F s).2 := by
  cases hc : s.cur with
  | none => have h : endSection F s = _ := (end_row F s).1 hc; rw [h]; exact hs
  | some c =>
    have hx : s.secs[c]? = some (s.secs[c]'(hs.cur c hc)) := List.getElem?_eq_getElem (hs.cur c hc)
    have h : endSection F s = _ := (end_row F s).2 c _ hc hx
    rw [h]
    have g : Good { s with cur := (s.secs[c]'(hs.cur c hc)).parent } := ⟨hs.child, hs.parent, fun d hd => hs.parent c _ hx d hd⟩
    by_cases h0 : F.inc ≤ s.ind
    · have h1 : dedent F { s with cur := (s.secs[c]'(hs.cur c hc)).parent } = _ := (indent_row F { s with cur := (s.secs[c]'(hs.cur c hc)).parent }).2.1 h0
      rw [h1]; exact ⟨g.child, g.parent, g.cur⟩
    · have h1 : dedent F { s with cur := (s.secs[c]'(hs.cur c hc)).parent } = _ := (indent_row F { s with cur := (s.secs[c]'(hs.cur c hc)).parent }).2.2 (by simpa using h0)
      rw [h1]; exact ⟨g.child, g.parent, g.cur⟩
end

/-! ### For the registry -/

def SmallTexts : Prop := JoinRow joinParts ∧ LongRow isLong ∧ MetaRow metaOpt metaPos ∧ MetavarRow metavarN ∧ ArgsRow formatArgs ∧ InvocationRow invocation ∧ HelpStringRow helpString
theorem smallTexts : SmallTexts := ⟨join_row, long_row, meta_row, metavar_row, args_row, invocation_row, helpString_row⟩
def Texts : Prop := BlanksRow oneSpace ∧ FillRow fillText ∧ SplitRow splitLines ∧ MarkRow markup ∧ TextRow formatText ∧ ParamsRow params ∧ SpecRow specAt ∧ ColorizeRow colorOf ∧ ExpandRow expandHelp
theorem texts : Texts := ⟨blanks_row, fill_row, split_row, mark_row, text_row, params_row, spec_row, colorize_row, expand_row⟩
def Entry : Prop := ActionRow oneAction ∧ WithSubsRow formatAction
theorem entry : Entry := ⟨action_row, withSubs_row⟩
/-- The depth of the model is enough for every formatter that `start_section`, `end_section` and the methods that add an item can make. -/
def Depth : Prop := ∀ {U : Type}, Good ({} : FSt U) ∧
  (∀ (s : FSt U) c x h ind level, Good s → s.secs[c]? = some x → Good { ind := ind, level := level, most := s.most, secs := s.secs.set c { x with items := x.items ++ [.sec s.secs.length] } ++ [{ parent := some c, heading := h, items := [] }], cur := some s.secs.length }) ∧
  (∀ (s : FSt U) c x i most, Good s → s.secs[c]? = some x → (∀ m, i ≠ .sec m) → Good { s with most := most, secs := s.secs.set c { x with items := x.items ++ [i] } }) ∧
  (∀ F (s : FSt U), Good s → Good (endSection F s).2) ∧
  ∀ (E : Env U) F (s : FSt U) k, Good s → 0 < s.secs.length → s.secs.length ≤ k → sectionHelp E F s.secs s.most (s.secs.length + 1) s.ind 0 = sectionHelp E F s.secs s.most k s.ind 0
def Sections : Prop := SectionRow sectionStep ∧ BreaksRow (breaks 0) ∧ HelpRow formatHelp ∧ Depth
theorem sections : Sections := ⟨section_row, breaks_row, help_row, fun {_} => ⟨good_new, fun s c x h ind level hs hx => good_start s hs c x hx h ind level, fun s c x i most hs hx hi => good_item s hs c x hx i hi most, fun F s hs => good_end F s hs,
  fun E F s k hs h0 hk => formatHelp_depth E F s hs h0 k hk⟩⟩
/-- `start_section` and then `end_section`: the indent, the level and the current section are as before. -/
def StartEnd : Prop := ∀ {U : Type} F h (s : FSt U) c x, s.cur = some c → s.secs[c]? = some x → 0 ≤ s.ind →
  (startSection F h >>= fun _ => endSection F) s = (.ok (), { s with secs := s.secs.set c { x with items := x.items ++ [.sec s.secs.length] } ++ [{ parent := some c, heading := h, items := [] }] })
def Filling : Prop := IndentRow indent dedent ∧ AddItemRow addItem ∧ StartRow startSection ∧ EndRow endSection ∧ AddTextRow addText addUsage ∧ BelowRow below ∧ AddArgumentRow addArgument addArguments ∧ StartEnd
theorem filling : Filling := ⟨indent_row, addItem_row, start_row, end_row, addText_row, below_row, addArgument_row, fun F h s c x hc hx h0 => start_end F h s c x hc hx h0⟩
/-- The theme is looked up once. -/
def ThemeOnce : Prop := ∀ {ω U : Type} (can can' : Val U → Op ω U Bool) (get get' : Op ω U Unit) (s s' : Color ω U) (b : Bool), themeOf can get s = (.ok b, s') → themeOf can' get' s' = (.ok b, s')
def Theme : Prop := InitRow init ∧ ColorRow setColor findTheme ∧ ThemeRow themeOf ∧ ThemeOnce
theorem theme : Theme := ⟨init_row, color_row, theme_row, fun can can' get get' s s' b h => theme_once can can' get get' s s' b h⟩
def Usage : Prop := PartRow usagePart ∧ GroupedRow grouped ∧ PartsRow usageParts ∧ WrappedRow wrapped ∧ UsageRow formatUsage
theorem usage : Usage := ⟨part_row, grouped_row, parts_row, wrapped_row, usage_row⟩
/-- The wrapped usage holds every part, in order, in lines that fit or have one part; and there is one way to cut the parts of a block. -/
def UsageLaw : Prop := ∀ {U : Type} (E : Env U),
  (∀ (F : Fmt) (pre tw : Int) opts pos, 0 ≤ pre → ∃ (first : List PStr) (rest : List (List PStr)) (n : Int),
    wrapped E F pre tw opts pos = join [32] first :: rest.map (lineText (spaces n)) ∧ first ++ rest.flatten = F.prog :: (opts ++ pos) ∧
    (first.length = 1 ∨ pre - 1 + cost E first ≤ tw) ∧ ∀ l ∈ rest, l ≠ [] ∧ (l.length = 1 ∨ n - 1 + cost E l ≤ tw)) ∧
  (∀ indent l, l ≠ [] → (∀ p ∈ l, E.decolor p = p) → ((lineText indent l).length : Int) = indent.length - 1 + cost E l) ∧
  ∀ width n start parts a b, Wraps E width n start parts a → Wraps E width n start parts b → a = b
theorem usageLaw : UsageLaw := fun E => ⟨fun F pre tw opts pos hp => usage_wraps E F pre tw opts pos hp, fun i l hl hc => line_length E i l hl hc, fun w n s p a b ha hb => wraps_unique E w n a b s p ha hb⟩
def UsageOnce : Prop := OnceLaw bothEntries
theorem usageOnce : UsageOnce := once_law
end PyLean.CoreLibs.ArgMod.Help
