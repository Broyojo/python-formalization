import PyLean.CoreLibs.ArgMod.HelpRows3

/-! `HelpFormatter`, continued: how it is filled, its theme and its constructor. Every statement gives the whole state after the call. -/

namespace PyLean.CoreLibs.ArgMod.Help

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {U : Type}
theorem bindF {α β : Type} (x : FM U α) (g : α → FM U β) (s : FSt U) : (x >>= g) s = match x s with | (.ok a, s') => g a s' | (.error e, s') => (.error e, s') := by
  rw [bind_run]; rcases x s with ⟨_ | _, _⟩ <;> rfl

/-- `_indent` and `_dedent`: the indent and the level go up and down together; an indent that falls below 0 is an AssertionError, and then the level stays. -/
def IndentRow (up down : ∀ {U : Type}, Fmt → FM U Unit) : Prop := ∀ {U : Type} F (s : FSt U),
  up F s = (.ok (), { s with ind := s.ind + F.inc, level := s.level + 1 }) ∧
  (F.inc ≤ s.ind → down F s = (.ok (), { s with ind := s.ind - F.inc, level := s.level - 1 })) ∧
  (s.ind < F.inc → down F s = (.error (.py "AssertionError" (cs "Indent decreased below 0.")), { s with ind := s.ind - F.inc }))
theorem indent_row : IndentRow indent dedent := by
  intro U F s
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩
  · have : 0 ≤ s.ind - F.inc := by omega
    simp only [dedent, bindF, setF, getF, this, if_true]
  · have : ¬ 0 ≤ s.ind - F.inc := by omega
    simp only [dedent, bindF, setF, getF, this, if_false]; rfl

/-- `_add_item`: the item goes to the end of the items of the current section, and nothing else changes; without a section, AttributeError. -/
def AddItemRow (f : ∀ {U : Type}, Item U → FM U Unit) : Prop := ∀ {U : Type} (i : Item U) (s : FSt U),
  (s.cur = none → f i s = (.error (.py "AttributeError" (cs "'NoneType' object has no attribute 'items'")), s)) ∧
  ∀ c x, s.cur = some c → s.secs[c]? = some x → f i s = (.ok (), { s with secs := s.secs.set c { x with items := x.items ++ [i] } })
theorem modify_set {A : Type} (g : A → A) : ∀ (l : List A) (c : Nat) (x : A), l[c]? = some x → l.modify c g = l.set c (g x)
  | [], c, x, h => by simp at h
  | a :: l, 0, x, h => by simp at h; subst h; rfl
  | a :: l, c + 1, x, h => by simp at h; simp [modify_set g l c x h]
theorem addItem_row : AddItemRow addItem := by
  intro U i s
  refine ⟨fun h => ?_, fun c x h hx => ?_⟩
  · simp only [addItem, bindF, getF, h]; rfl
  · simp only [addItem, bindF, getF, h, setF, modify_set _ _ _ _ hx]

/-- `start_section` and `_Section.__init__`: one more indent; a new section, empty, with this heading, whose parent is the current one, becomes an item of that and the current one. -/
def StartRow (f : ∀ {U : Type}, Fmt → Option PStr → FM U Unit) : Prop := ∀ {U : Type} F h (s : FSt U) c x, s.cur = some c → s.secs[c]? = some x →
  f F h s = (.ok (), { ind := s.ind + F.inc, level := s.level + 1, most := s.most, secs := s.secs.set c { x with items := x.items ++ [.sec s.secs.length] } ++ [{ parent := some c, heading := h, items := [] }], cur := some s.secs.length })
theorem start_row : StartRow startSection := by
  intro U F h s c x hc hx
  have hl : c < s.secs.length := (List.getElem?_eq_some_iff.1 hx).1
  have h' : (s.secs ++ [({ parent := s.cur, heading := h } : Sec U)])[c]? = some x := by rw [List.getElem?_append_left hl]; exact hx
  simp only [startSection, indent, addItem, bindF, getF, setF, hc] at h' ⊢
  rw [modify_set _ _ _ _ h', List.set_append_left _ _ hl]
/-- `end_section`: back to the parent, and one indent less, with the error of `_dedent`; without a section, AttributeError. -/
def EndRow (f : ∀ {U : Type}, Fmt → FM U Unit) : Prop := ∀ {U : Type} F (s : FSt U),
  (s.cur = none → f F s = (.error (.py "AttributeError" (cs "'NoneType' object has no attribute 'parent'")), s)) ∧
  ∀ c x, s.cur = some c → s.secs[c]? = some x → f F s = dedent F { s with cur := x.parent }
theorem end_row : EndRow endSection := by
  intro U F s
  refine ⟨fun h => ?_, fun c x h hx => ?_⟩
  · simp only [endSection, bindF, getF, h]; rfl
  · simp only [endSection, bindF, getF, h, setF, hx, Option.getD_some]
/-- A section that is started and ended leaves the indent, the level and the current section as they were, and one more section. -/
theorem start_end (F : Fmt) (h : Option PStr) (s : FSt U) (c : Nat) (x : Sec U) (hc : s.cur = some c) (hx : s.secs[c]? = some x) (h0 : 0 ≤ s.ind) :
    (startSection F h >>= fun _ => endSection F) s = (.ok (), { s with secs := s.secs.set c { x with items := x.items ++ [.sec s.secs.length] } ++ [{ parent := some c, heading := h, items := [] }] }) := by
  have h1 : startSection F h s = _ := start_row F h s c x hc hx
  rw [bindF, h1]
  have h2 := (end_row F { ind := s.ind + F.inc, level := s.level + 1, most := s.most, secs := s.secs.set c { x with items := x.items ++ [.sec s.secs.length] } ++ [{ parent := some c, heading := h, items := [] }], cur := some s.secs.length }).2 s.secs.length { parent := some c, heading := h, items := [] } rfl (by simp)
  have h3 := (indent_row F { ind := s.ind + F.inc, level := s.level + 1, most := s.most, secs := s.secs.set c { x with items := x.items ++ [.sec s.secs.length] } ++ [{ parent := some c, heading := h, items := [] }], cur := some c }).2.1 (by dsimp only; omega)
  refine h2.trans (h3.trans ?_)
  simp only [hc, Int.add_sub_cancel]

/-- `add_text` and `add_usage`: nothing for `SUPPRESS`, and for a text of None; else the item. -/
def AddTextRow (t : ∀ {U : Type}, Option PStr → FM U Unit) (u : ∀ {U : Type}, Option PStr → List (Act U) → List (Group U) → Option PStr → FM U Unit) : Prop := ∀ {U : Type} (s : FSt U),
  t none s = (.ok (), s) ∧ t (some SUPPRESS) s = (.ok (), s) ∧ (∀ x, x ≠ SUPPRESS → t (some x) s = addItem (.text x) s) ∧
  ∀ a g p, u (some SUPPRESS) a g p s = (.ok (), s) ∧ ∀ x, x ≠ some SUPPRESS → u x a g p s = addItem (.usage x a g p) s
theorem addText_row : AddTextRow addText addUsage := by
  intro U s
  refine ⟨rfl, ?_, fun x h => ?_, fun a g p => ⟨?_, fun x h => ?_⟩⟩
  · simp only [addText, if_true]; rfl
  · simp only [addText, h, if_false]
  · simp only [addUsage, if_true]; rfl
  · simp only [addUsage, h, if_false]

/-- `_iter_indented_subactions`, as `add_argument` uses it: nothing without `_get_subactions`; else its actions, in turn, with one more indent, which is taken back after the last, and is left when an
action raises. What is made of each here is its length with the indent. -/
def BelowRow (f : ∀ {U : Type}, Env U → Fmt → Act U → FM U (List Int)) : Prop := ∀ {U : Type} (E : Env U) F (a : Act U) (s : FSt U),
  (E.subs a = none → f E F a s = (.ok [], s)) ∧
  ∀ l, E.subs a = some l →
    (∀ e, l.mapM (longest E F (s.ind + F.inc)) = .error e → f E F a s = (.error e, { s with ind := s.ind + F.inc, level := s.level + 1 })) ∧
    ∀ r, l.mapM (longest E F (s.ind + F.inc)) = .ok r → 0 ≤ s.ind → f E F a s = (.ok r, s)
theorem longests_eq (E : Env U) (F : Fmt) (s : FSt U) : ∀ l : List (Act U), longests E F l s = (l.mapM (longest E F s.ind), s)
  | [] => rfl
  | a :: l => by
    have ih := longests_eq E F s l
    simp only [longests, bindF, getF, liftF, List.mapM_cons]
    cases longest E F s.ind a with
    | error e => rfl
    | ok k =>
      dsimp only
      rw [ih]
      cases l.mapM (longest E F s.ind) <;> rfl
theorem below_row : BelowRow below := by
  intro U E F a s
  refine ⟨fun h => by simp only [below, h]; rfl, fun l h => ⟨fun e he => ?_, fun r hr h0 => ?_⟩⟩
  · simp only [below, h, bindF, (indent_row F s).1, longests_eq]; rw [he]
  · simp only [below, h, bindF, (indent_row F s).1, longests_eq]; rw [hr]
    have h3 : dedent F { s with ind := s.ind + F.inc, level := s.level + 1 } = _ := (indent_row F { s with ind := s.ind + F.inc, level := s.level + 1 }).2.1 (by dsimp only; omega)
    dsimp only
    rw [h3]
    simp only [Int.add_sub_cancel]; rfl

/-- `add_argument`: nothing for a help of `SUPPRESS`; else the longest name so far, of the action and those below it, each with its indent, and the item. `add_arguments`: each in turn, up to the first
error. -/
def AddArgumentRow (f : ∀ {U : Type}, Env U → Fmt → Act U → FM U Unit) (g : ∀ {U : Type}, Env U → Fmt → List (Act U) → FM U Unit) : Prop := ∀ {U : Type} (E : Env U) F (s : FSt U),
  (∀ a : Act U, a.help = some SUPPRESS → f E F a s = (.ok (), s)) ∧
  (∀ a : Act U, a.help ≠ some SUPPRESS →
    (∀ e, longest E F s.ind a = .error e → f E F a s = (.error e, s)) ∧
    ∀ k, longest E F s.ind a = .ok k →
      (∀ e s', below E F a s = (.error e, s') → f E F a s = (.error e, s')) ∧
      ∀ l s', below E F a s = (.ok l, s') → f E F a s = addItem (.action a) { s' with most := max s'.most (l.foldl max k) }) ∧
  g E F [] s = (.ok (), s) ∧ ∀ a l, g E F (a :: l) s = match f E F a s with | (.ok _, s') => g E F l s' | (.error e, s') => (.error e, s')
theorem addArgument_row : AddArgumentRow addArgument addArguments := by
  intro U E F s
  refine ⟨fun a h => by simp only [addArgument, h, if_true]; rfl, fun a h => ⟨fun e he => ?_, fun k hk => ⟨fun e s' hb => ?_, fun l s' hb => ?_⟩⟩, rfl, fun a l => ?_⟩
  · simp only [addArgument, h, if_false, bindF, getF, liftF, he]
  · simp only [addArgument, h, if_false, bindF, getF, liftF, hk, hb]
  · simp only [addArgument, h, if_false, bindF, getF, liftF, hk, hb, setF]
  · show (addArgument E F a >>= fun _ => addArguments E F l) s = match addArgument E F a s with | (.ok _, s') => addArguments E F l s' | (.error e, s') => (.error e, s')
    rw [bindF]
    rcases addArgument E F a s with ⟨_ | _, _⟩ <;> rfl
end

/-! ### Wrong functions -/

def AH : Act Nat := { opts := [cs "-a"], nargs := .num 0 }
/-- What a call leaves, without the actions. -/
structure View where
  err : Option (Exc Nat)
  ind : Int
  level : Int
  most : Int
  parents : List (Option Nat)
  heads : List (Option PStr)
  items : List Nat
  cur : Option Nat
  deriving DecidableEq
def view (r : Except (Exc Nat) Unit × FSt Nat) : View :=
  ⟨match r.1 with | .ok _ => none | .error e => some e, r.2.ind, r.2.level, r.2.most, r.2.secs.map (·.parent), r.2.secs.map (·.heading), r.2.secs.map (·.items.length), r.2.cur⟩
theorem indent_wrong :
    ¬ IndentRow (fun F => setF fun s => { s with ind := s.ind + F.inc }) dedent ∧ ¬ IndentRow (fun _ => setF fun s => { s with ind := s.ind + 2, level := s.level + 1 }) dedent ∧ ¬ IndentRow dedent dedent ∧
    ¬ IndentRow indent (fun F => setF fun s => { s with ind := s.ind - F.inc, level := s.level - 1 }) ∧ ¬ IndentRow indent (fun F => setF fun s => { s with ind := max 0 (s.ind - F.inc), level := s.level - 1 }) ∧ ¬ IndentRow indent (fun _ => pure ()) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg view (h F0 {}).1) (by decide +kernel)
  · exact absurd (congrArg view (h { F0 with inc := 3 } {}).1) (by decide +kernel)
  · exact absurd (congrArg view (h F0 {}).1) (by decide +kernel)
  · exact absurd (congrArg view ((h F0 {}).2.2 (by decide))) (by decide +kernel)
  · exact absurd (congrArg view ((h F0 {}).2.2 (by decide))) (by decide +kernel)
  · exact absurd (congrArg view ((h F0 { ind := 2 }).2.1 (by decide))) (by decide +kernel)
theorem addItem_wrong :
    ¬ AddItemRow (fun _ => pure ()) ∧ ¬ AddItemRow (fun i => setF fun s => { s with secs := s.secs.modify 0 fun x => { x with items := x.items ++ [i] } }) ∧ ¬ AddItemRow (fun i => do addItem i; addItem i) := by
  let S : FSt Nat := { secs := [{}, {}], cur := some 1 }
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact absurd (congrArg view ((h (.text []) S).2 1 {} rfl rfl)) (by decide +kernel)
theorem start_wrong :
    ¬ StartRow (fun _ h => startSection { inc := 0 } h) ∧ ¬ StartRow (fun F _ => startSection F none) ∧ ¬ StartRow (fun F h => do startSection F h; setF fun s => { s with cur := some 0 }) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact absurd (congrArg view (h F0 (some [104]) {} 0 {} rfl rfl)) (by decide +kernel)
theorem end_wrong :
    ¬ EndRow dedent ∧ ¬ EndRow (fun _ => do let s ← getF; setF fun x => { x with cur := s.cur.bind fun c => (s.secs[c]?.getD {}).parent }) ∧ ¬ EndRow (fun F => do endSection F; setF fun s => { s with cur := some 0 }) := by
  let S : FSt Nat := { ind := 6, level := 3, secs := [{}, {}, { parent := some 1 }], cur := some 2 }
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact absurd (congrArg view ((h F0 S).2 2 { parent := some 1 } rfl rfl)) (by decide +kernel)
theorem addText_wrong :
    ¬ AddTextRow (fun t => addItem (.text (t.getD []))) addUsage ∧ ¬ AddTextRow (fun t => match t with | none => pure () | some t => if t = [] then pure () else addText (some t)) addUsage ∧ ¬ AddTextRow (fun _ => pure ()) addUsage ∧
    ¬ AddTextRow addText (fun u a g p => addItem (.usage u a g p)) ∧ ¬ AddTextRow addText (fun u a g p => if u = none then pure () else addUsage u a g p) ∧ ¬ AddTextRow addText (fun u a g p => if a.isEmpty then pure () else addUsage u a g p) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg view (h ({} : FSt Nat)).1) (by decide +kernel)
  · exact absurd (congrArg view ((h ({} : FSt Nat)).2.2.1 [] (by decide))) (by decide +kernel)
  · exact absurd (congrArg view ((h ({} : FSt Nat)).2.2.1 [] (by decide))) (by decide +kernel)
  · exact absurd (congrArg view ((h ({} : FSt Nat)).2.2.2 [] [] none).1) (by decide +kernel)
  · exact absurd (congrArg view (((h ({} : FSt Nat)).2.2.2 [] [] none).2 none (by decide))) (by decide +kernel)
  · exact absurd (congrArg view (((h ({} : FSt Nat)).2.2.2 [] [] none).2 none (by decide))) (by decide +kernel)
/-- The same view for a list of lengths. -/
def viewL (r : Except (Exc Nat) (List Int) × FSt Nat) : Option (List Int) × Int := ((match r.1 with | .ok l => some l | .error _ => none), r.2.ind)
theorem below_wrong :
    ¬ BelowRow (fun E F a => longests E F ((E.subs a).getD [])) ∧ ¬ BelowRow (fun _ _ _ => pure []) ∧ ¬ BelowRow (fun E F a => do indent F; longests E F ((E.subs a).getD [])) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact absurd (congrArg viewL (((h E0 F0 { AH with id := 9 } {}).2 _ rfl).2 _ rfl (by decide))) (by decide +kernel)
theorem addArgument_wrong :
    ¬ AddArgumentRow (fun E F a => addArgument E F { a with help := none }) addArguments ∧ ¬ AddArgumentRow (fun _ _ a => addItem (.action a)) (fun E F l => addArguments E F l) ∧
    ¬ AddArgumentRow addArgument (fun E F l => addArguments E F (l.take 1)) ∧ ¬ AddArgumentRow addArgument (fun E F l => addArguments E F l.reverse) ∧ ¬ AddArgumentRow addArgument (fun _ _ _ => pure ()) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg view ((h E0 F0 {}).1 { AH with help := some SUPPRESS } rfl)) (by decide +kernel)
  · exact absurd (congrArg view (((h E0 F0 {}).2.1 AH (by decide)).2 _ rfl |>.2 [] {} rfl)) (by decide +kernel)
  · exact absurd (congrArg view ((h E0 F0 {}).2.2.2 AH [AH])) (by decide +kernel)
  · exact absurd (congrArg view ((h E0 F0 {}).2.2.2 AH [{ AH with nargs := .bad }])) (by decide +kernel)
  · exact absurd (congrArg view ((h E0 F0 {}).2.2.2 AH [])) (by decide +kernel)

/-! ### The theme -/

section
variable {ω U : Type}
theorem bindC {α β : Type} (x : CM ω U α) (g : α → CM ω U β) (s : Color ω U) : (x >>= g) s = match x s with | (.ok a, s') => g a s' | (.error e, s') => (.error e, s') := by
  rw [bind_run]; rcases x s with ⟨_ | _, _⟩ <;> rfl
/-- `_set_color` keeps the setting and the file and forgets the theme. `_get_theme_and_decolor`: without colour nothing outside is asked; with it `can_colorize` is asked about the file, once, and the
theme of `_colorize` is taken if it says yes; an exception leaves the caches as they were. -/
def ColorRow (set : ∀ {ω U : Type}, Bool → Val U → CM ω U Unit) (find : ∀ {ω U : Type}, (Val U → Op ω U Bool) → Op ω U Unit → CM ω U Unit) : Prop := ∀ {ω U : Type} (can : Val U → Op ω U Bool) (get : Op ω U Unit) (s : Color ω U),
  (∀ c f, set c f s = (.ok (), { color := c, file := f, cache := none, ext := s.ext })) ∧
  (s.color = false → find can get s = (.ok (), { s with cache := some false })) ∧
  (s.color = true →
    (∀ e w, can s.file s.ext = (.error e, w) → find can get s = (.error e, { s with ext := w })) ∧
    (∀ w, can s.file s.ext = (.ok false, w) → find can get s = (.ok (), { s with cache := some false, ext := w })) ∧
    ∀ w, can s.file s.ext = (.ok true, w) → (∀ e w', get w = (.error e, w') → find can get s = (.error e, { s with ext := w' })) ∧ (∀ u w', get w = (.ok u, w') → find can get s = (.ok (), { s with cache := some true, ext := w' })))
theorem color_row : ColorRow setColor findTheme := by
  intro ω U can get s
  refine ⟨fun _ _ => rfl, fun h => ?_, fun h => ⟨fun e w hc => ?_, fun w hc => ?_, fun w hc => ⟨fun e w' hg => ?_, fun u w' hg => ?_⟩⟩⟩ <;> simp only [findTheme, bindC, getC, h, if_true, Bool.false_eq_true, if_false, runC, setCache, *]
/-- `_theme` and `_decolor`: what is kept, without asking; else what `_get_theme_and_decolor` finds. -/
def ThemeRow (f : ∀ {ω U : Type}, (Val U → Op ω U Bool) → Op ω U Unit → CM ω U Bool) : Prop := ∀ {ω U : Type} (can : Val U → Op ω U Bool) (get : Op ω U Unit) (s : Color ω U),
  (∀ b, s.cache = some b → f can get s = (.ok b, s)) ∧
  (s.cache = none → (∀ e s', findTheme can get s = (.error e, s') → f can get s = (.error e, s')) ∧ ∀ u s', findTheme can get s = (.ok u, s') → f can get s = (.ok (s'.cache.getD false), s'))
theorem theme_row : ThemeRow themeOf := by
  intro ω U can get s
  refine ⟨fun b h => by simp only [themeOf, bindC, getC, h]; rfl, fun h => ⟨fun e s' hf => ?_, fun u s' hf => ?_⟩⟩ <;> simp only [themeOf, bindC, getC, h, hf]; rfl
/-- After one use of the theme that does not raise, every other use gives the same and asks nothing outside, until `_set_color` is called. -/
theorem theme_once (can can' : Val U → Op ω U Bool) (get get' : Op ω U Unit) (s s' : Color ω U) (b : Bool) (h : themeOf can get s = (.ok b, s')) : themeOf can' get' s' = (.ok b, s') := by
  have key : s'.cache = some b := by
    cases hc : s.cache with
    | some c => cases ((theme_row can get s).1 c hc).symm.trans h; exact hc
    | none =>
      cases hf : findTheme can get s with
      | mk r t => cases r with
        | error e => cases (((theme_row can get s).2 hc).1 e t hf).symm.trans h
        | ok u =>
          have h := (((theme_row can get s).2 hc).2 u t hf).symm.trans h
          have ht : t.cache.isSome := by
            cases hs : s.color with
            | false => cases ((color_row can get s).2.1 hs).symm.trans hf; rfl
            | true =>
              have hr := (color_row can get s).2.2 hs
              cases hk : can s.file s.ext with
              | mk q w => cases q with
                | error e => cases (hr.1 e w hk).symm.trans hf
                | ok q => cases q with
                  | false => cases (hr.2.1 w hk).symm.trans hf; rfl
                  | true => cases hg : get w with
                    | mk p w' => cases p with
                      | error e => cases ((hr.2.2 w hk).1 e w' hg).symm.trans hf
                      | ok p => cases ((hr.2.2 w hk).2 p w' hg).symm.trans hf; rfl
          cases h
          cases hv : s'.cache with
          | none => rw [hv] at ht; cases ht
          | some v => rfl
  exact (theme_row can' get' s').1 b key

/-- `HelpFormatter.__init__`: the width is the one given, or two less than the terminal, which is asked only then; the column of the help is `max_help_position`, or less: 20 less than the width, but not
less than two indents. The formatter has one empty section, the root, which is the current one, no indent, and no colour. -/
def InitRow (f : ∀ {ω U : Type}, Op ω U Int → Int → Int → Option Int → CM ω U ((Int × Int) × FSt U)) : Prop := ∀ {ω U : Type} (term : Op ω U Int) inc maxHelp (s : Color ω U),
  let fin (w : Int) (e : ω) : Except (Exc U) ((Int × Int) × FSt U) × Color ω U :=
    (.ok ((min maxHelp (max (w - 20) (inc * 2)), w), { ind := 0, level := 0, most := 0, secs := [{ parent := none, heading := none, items := [] }], cur := some 0 }), { color := false, file := .none, cache := none, ext := e })
  (∀ w, f term inc maxHelp (some w) s = fin w s.ext) ∧
  (∀ e w', term s.ext = (.error e, w') → f term inc maxHelp none s = (.error e, { s with ext := w' })) ∧
  ∀ c w', term s.ext = (.ok c, w') → f term inc maxHelp none s = fin (c - 2) w'
theorem init_row : InitRow init := by
  intro ω U term inc maxHelp s
  refine ⟨fun w => rfl, fun e w' h => ?_, fun c w' h => ?_⟩
  · simp only [init, bindC, runC, h]
  · simp only [init, bindC, runC, h, setColor, widths, Option.getD_none]; rfl
end
/-- An outside that counts its calls. -/
def can0 (b : Bool) : Val Nat → Op Nat Nat Bool := fun _ n => (.ok b, n + 1)
def get0 : Op Nat Nat Unit := fun n => (.ok (), n + 1)
def viewC {α : Type} (g : α → Int) (r : Except (Exc Nat) α × Color Nat Nat) : Option Int × Bool × Option Bool × Nat := ((match r.1 with | .ok a => some (g a) | .error _ => none), r.2.color, r.2.cache, r.2.ext)
theorem color_wrong :
    ¬ ColorRow (fun c f s => (.ok (), { s with color := c, file := f })) findTheme ∧ ¬ ColorRow (fun _ f => setColor true f) findTheme ∧ ¬ ColorRow (fun _ _ => pure ()) findTheme ∧
    ¬ ColorRow setColor (fun _ _ => setCache true) ∧ ¬ ColorRow setColor (fun can get => do let _ ← runC (can .none); findTheme can get) ∧ ¬ ColorRow setColor (fun _ get => do runC get; setCache true) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg (viewC fun _ => 0) ((h (can0 true) get0 { cache := some true, ext := 0 }).1 false .none)) (by decide +kernel)
  · exact absurd (congrArg (viewC fun _ => 0) ((h (can0 true) get0 { cache := some true, ext := 0 }).1 false .none)) (by decide +kernel)
  · exact absurd (congrArg (viewC fun _ => 0) ((h (can0 true) get0 { cache := some true, ext := 0 }).1 false .none)) (by decide +kernel)
  all_goals exact absurd (congrArg (viewC fun _ => 0) ((h (can0 false) get0 { ext := 0 }).2.1 rfl)) (by decide +kernel)
theorem theme_wrong :
    ¬ ThemeRow (fun can get => do findTheme can get; themeOf can get) ∧ ¬ ThemeRow (fun _ _ => pure false) ∧ ¬ ThemeRow (fun _ _ s => (.ok (s.cache.getD false), s)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg (viewC fun b => if b then 1 else 0) ((h (can0 false) get0 { color := true, cache := some true, ext := 0 }).1 true rfl)) (by decide +kernel)
  · exact absurd (congrArg (viewC fun b => if b then 1 else 0) ((h (can0 false) get0 { color := true, cache := some true, ext := 0 }).1 true rfl)) (by decide +kernel)
  · exact absurd (congrArg (viewC fun b => if b then 1 else 0) (((h (can0 true) get0 { color := true, ext := 0 }).2 rfl).2 _ _ rfl)) (by decide +kernel)
theorem init_wrong :
    ¬ InitRow (fun t i m w => init t i m (some (w.getD 80))) ∧ ¬ InitRow (fun t i m w => init t i (m + 1) w) ∧ ¬ InitRow (fun t i m w => do let _ ← runC t; init t i m w) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg (viewC fun a => a.1.2) ((h (fun n => (.ok 50, n)) 2 24 { ext := 0 }).2.2 50 0 rfl)) (by decide +kernel)
  · exact absurd (congrArg (viewC fun a => a.1.1) ((h (fun n => (.ok 50, n)) 2 24 { ext := 0 }).1 80)) (by decide +kernel)
  · exact absurd (congrArg (viewC fun a => a.1.2) ((h (fun n => (.ok 50, n + 1)) 2 24 { ext := 0 }).1 80)) (by decide +kernel)
end PyLean.CoreLibs.ArgMod.Help
