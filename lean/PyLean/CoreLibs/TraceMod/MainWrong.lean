import PyLean.CoreLibs.TraceMod.Main

/-! `main()` of Lib/trace.py: its law has one solution, and wrong functions. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.TraceMod
open PyLean.CoreLibs.PstatsMod

theorem strips_all (l : List Txt) : ∃ m, Each Strip l m := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons t l ih => obtain ⟨r, hr⟩ := strip_all t; obtain ⟨m, hm⟩ := ih; exact ⟨r :: m, .cons hr hm⟩
theorem then_one {ω α β : Type} {x x' : R β × ω} {m : ω → R α × ω} {w : ω} {P P' : α → ω → Prop} (h : Then x m w P) (h' : Then x' m w P') (hk : ∀ a v, P a v → P' a v → x = x') : x = x' := by
  rcases hm : m w with ⟨e | a, v⟩
  · exact (h.1 _ _ hm).trans (h'.1 _ _ hm).symm
  · exact hk _ _ (h.2 _ _ hm) (h'.2 _ _ hm)
theorem reports_one {ω : Type} (W : Prog ω) {o t x x' w} (h : Reports W o t x w) (h' : Reports W o t x' w) : x = x' :=
  then_one h h' fun r v a b => by
    cases hn : o.noReport with
    | true => exact (a.1 hn).trans (b.1 hn).symm
    | false => exact (a.2 hn).trans (b.2 hn).symm
theorem main_one {f : MainFn} (h : MainLaw @f) {ω : Type} (W : Prog ω) (o : Opts) (w : ω) : f W o w = mainBody W o w := by
  obtain ⟨mods, hm⟩ := strips_all ((o.ignoreModule.map (splitC 44)).flatten)
  obtain ⟨q, v, hq⟩ := alldirs_all W o.ignoreDir w
  have a := h ω W o w _ mods (forall_split 44 _) hm q v hq
  have b := main_law ω W o w _ mods (forall_split 44 _) hm q v hq
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  rcases q with e | dirs
  · exact (a1 _ rfl).trans (b1 _ rfl).symm
  · obtain ⟨a3, a4, a5⟩ := a2 _ rfl; obtain ⟨b3, b4, b5⟩ := b2 _ rfl
    by_cases hr : ∃ m, Refused o m
    · obtain ⟨m, hr⟩ := hr; exact (a3 m hr).trans (b3 m hr).symm
    · have hr : ∀ m, ¬Refused o m := fun m h => hr ⟨m, h⟩
      cases h0 : o.report with
      | true =>
        rcases hf : o.file with _ | f
        · exact absurd (.inl ⟨h0, .inl hf, rfl⟩) (hr needsFile)
        · by_cases hn : f = []
          · subst hn; exact absurd (.inl ⟨h0, .inr hf, rfl⟩) (hr needsFile)
          · exact then_one (a4 f h0 hf hn) (b4 f h0 hf hn) fun _ _ x y => x.trans y.symm
      | false =>
        rcases hp : o.progname with _ | p
        · refine absurd ?_ (not_exists.2 hr)
          by_cases c1 : o.trace = true ∨ o.count = true ∨ o.listfuncs = true ∨ o.trackcalls = true
          · by_cases c2 : o.listfuncs = true ∧ (o.count = true ∨ o.trace = true)
            · exact ⟨_, .inr ⟨h0, .inr (.inl ⟨c1, c2, rfl⟩)⟩⟩
            · by_cases c3 : o.summary = true ∧ o.count = false
              · exact ⟨_, .inr ⟨h0, .inr (.inr (.inl ⟨c1, c2, c3, rfl⟩))⟩⟩
              · exact ⟨_, .inr ⟨h0, .inr (.inr (.inr ⟨c1, c2, c3, hp, rfl⟩))⟩⟩
          · exact ⟨_, .inr ⟨h0, .inl ⟨c1, rfl⟩⟩⟩
        · refine then_one (a5 p h0 hr hp) (b5 p h0 hr hp) fun t u x y => ?_
          have x := x _ (runs_all W o p t u); have y := y _ (runs_all W o p t u)
          rcases ht : (tried W o p t u).1 with e | r
          · obtain ⟨x1, x2, x3⟩ := x.2 e ht; obtain ⟨y1, y2, y3⟩ := y.2 e ht
            cases i1 : W.isOS e with
            | true => exact then_one (x1 i1) (y1 i1) fun _ _ x y => then_one x y fun _ _ x y => x.trans y.symm
            | false => cases i2 : W.isExit e with
              | true => exact reports_one W (x2 i1 i2) (y2 i1 i2)
              | false => exact (x3 i1 i2).trans (y3 i1 i2).symm
          · exact reports_one W (x.1 r ht) (y.1 r ht)

/-! ### Wrong functions -/

section
variable {ω : Type} (W : Prog ω)
/-- Refused before the directories are looked at; a module with its white space; count and trace exchanged; an OSError goes out; SystemExit goes out; the results reported in any case; --listfuncs with --count not refused; --summary alone not refused; the arguments of the program left out; the module run as a file; an empty --file taken for a name -/
def wMa1 (o : Opts) (w : ω) : R Unit × ω := if o.report = true ∧ o.file = none then fails W needsFile w else mainBody W o w
def wMa2 (o : Opts) (w : ω) : R Unit × ω := (ignoredDirs W o.ignoreDir >>= rest W o (o.ignoreModule.flatMap (splitC 44))) w
def wMa3 (o : Opts) (w : ω) : R Unit × ω := mainBody { W with tracer := fun t => W.tracer { t with count := t.trace, trace := t.count } } o w
def wMa4 (o : Opts) (w : ω) : R Unit × ω := mainBody { W with isOS := fun _ => false } o w
def wMa5 (o : Opts) (w : ω) : R Unit × ω := mainBody { W with isExit := fun _ => false } o w
def wMa6 (o : Opts) (w : ω) : R Unit × ω := mainBody W { o with noReport := false } w
def wMa7 (o : Opts) (w : ω) : R Unit × ω := if o.listfuncs = true ∧ o.count = true then mainBody { W with tracer := fun t => W.tracer { t with countfuncs := true } } { o with listfuncs := false } w else mainBody W o w
def wMa8 (o : Opts) (w : ω) : R Unit × ω := mainBody W { o with summary := o.summary && o.count } w
def wMa9 (o : Opts) (w : ω) : R Unit × ω := mainBody W { o with arguments := [] } w
def wMa10 (o : Opts) (w : ω) : R Unit × ω := mainBody W { o with module := false } w
def wMa11 (o : Opts) (w : ω) : R Unit × ω := match ignoredDirs W o.ignoreDir w with | (.ok _, v) => if o.report = true ∧ o.file = some [] then (of (W.coverage []) >>= fun r => of (W.write r o.missing o.summary o.coverdir)) v else mainBody W o w | r => mainBody W o w
end
def bit (b : Bool) : Nat := if b then 1 else 0
/-- A log. The program ends with the exception 'ends'; 10 is an OSError, 6 is SystemExit. -/
def MW (ends : Option Nat) : Prog (List Nat) where
  refuse m w := (.ext 2, m ++ w)
  getPath n w := (.ok (tx "/lib"), 20 :: w)
  expandvars t w := (.ok t, 21 :: w)
  expanduser t w := (.ok t, 22 :: w)
  coverage f w := (.ok 1, 23 :: f ++ w)
  tracer t w := (.ok 2, [24, bit t.count, bit t.trace, bit t.countfuncs, bit t.countcallers, bit t.timing] ++ t.ignoremods.flatten ++ [0] ++ t.ignoredirs.flatten ++ w)
  results t w := (.ok 3, 25 :: w)
  runctx _ c _ w := (match ends with | some n => .error (.ext n) | none => .ok (), 26 :: c :: w)
  write _ a b _ w := (.ok (), 27 :: bit a :: bit b :: w)
  details n w := (.ok ⟨7, tx "/m.py", [], 8, 9⟩, 28 :: w)
  setArgv l w := 29 :: l.flatten ++ w
  setPath0 d w := (.ok (), 30 :: d ++ w)
  argv0 w := (.ok [31], w)
  openCode n w := (.ok 4, 32 :: w)
  read _ w := (.ok 5, w)
  close _ w := (none, 33 :: w)
  compile _ _ w := (.ok 6, w)
  isOS e := e = .ext 10
  isExit e := e = .ext 6
  str _ w := (.ok [34], w)
theorem no_main {f : MainFn} (e : Option Nat) (o : Opts) (h : f (MW e) o [] ≠ mainBody (MW e) o []) : ¬MainLaw @f := fun hf => h (main_one hf _ _ _)
def prog1 : Opts := { count := true, progname := some (tx "d/p.py"), arguments := [tx "a"] }
theorem wMa1_no : ¬MainLaw @wMa1 := no_main none { report := true, ignoreDir := [[]] } (by decide +kernel)
theorem wMa2_no : ¬MainLaw @wMa2 := no_main none { prog1 with ignoreModule := [tx "a, b"] } (by decide +kernel)
theorem wMa3_no : ¬MainLaw @wMa3 := no_main none prog1 (by decide +kernel)
theorem wMa4_no : ¬MainLaw @wMa4 := no_main (some 10) prog1 (by decide +kernel)
theorem wMa5_no : ¬MainLaw @wMa5 := no_main (some 6) prog1 (by decide +kernel)
theorem wMa6_no : ¬MainLaw @wMa6 := no_main none { prog1 with noReport := true } (by decide +kernel)
theorem wMa7_no : ¬MainLaw @wMa7 := no_main none { prog1 with listfuncs := true } (by decide +kernel)
theorem wMa8_no : ¬MainLaw @wMa8 := no_main none { trace := true, summary := true, progname := some [1] } (by decide +kernel)
theorem wMa9_no : ¬MainLaw @wMa9 := no_main none prog1 (by decide +kernel)
theorem wMa10_no : ¬MainLaw @wMa10 := no_main none { prog1 with module := true } (by decide +kernel)
theorem wMa11_no : ¬MainLaw @wMa11 := no_main none { report := true, file := some [] } (by decide +kernel)
end PyLean.CoreLibs.TraceMod
