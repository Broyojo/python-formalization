import PyLean.TextLibs.Dt.RunnerLaw2

/-! The laws of DocTestRunner.run and summarize -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### run -/
/-- t is utf-8, in small or large letters. -/
def Utf8Name (t : T) : Prop := t.length = 5 ∧ ∀ i : Nat, (t[i]?).map (fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c) = (cs "utf-8")[i]?
theorem utf8_iff (t : T) : Utf8Name t ↔ isUtf8 t = true := by
  unfold isUtf8 Utf8Name; rw [beq_iff_eq]
  constructor
  · rintro ⟨_, h⟩; exact List.ext_getElem? fun i => by rw [List.getElem?_map]; exact h i
  · intro h; exact ⟨by have := congrArg List.length h; rw [List.length_map] at this; exact this, fun i => by rw [← List.getElem?_map, h]⟩
def FlagsAt (test flags : V) (w : World) (s : S) (y : R V) : Prop := (flags = .none → Read test "globs" w s y fun g s => y = w.ask "_extract_future_flags" [g] s) ∧ (¬flags = .none → y = (.ok flags, s))
/-- Without out: write of sys.stdout, or, for another encoding than UTF-8, the writer that encodes -/
def OutAt (out stdout : V) (w : World) (s : S) (y : R V) : Prop := (out = .none → Read stdout "encoding" w s y fun e s => (e = .none → y = w.ask "getattr" [stdout, .str (cs "write")] s) ∧
  (¬e = .none → IsText e s y fun t => (Utf8Name t → y = w.ask "getattr" [stdout, .str (cs "write")] s) ∧ (¬Utf8Name t → y = (.ok (V.list [.meth (cs "out"), e, stdout]), s)))) ∧ (¬out = .none → y = (.ok out, s))
theorem flagsAt_iff {a b w s y} : FlagsAt a b w s y ↔ y = pickFlags a b w s := by
  unfold pickFlags; simp only [bind_run, ite_run]; exact if_iff (read_iff fun _ _ => Iff.rfl) Iff.rfl
theorem outAt_iff {a b w s y} : OutAt a b w s y ↔ y = pickOut a b w s := by
  unfold OutAt pickOut; simp only [utf8_iff, bind_run, ite_run]
  exact if_iff (read_iff fun _ _ => if_iff Iff.rfl (isText_iff fun _ => if_iff Iff.rfl Iff.rfl)) Iff.rfl
def WriterAt (encoding stdout v : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "encode" [v, encoding, st "backslashreplace"] s) y fun b s => On (w.ask "str" [b, encoding] s) y fun t s => On (w.ask "write" [stdout, t] s) y fun _ s => y = (.ok .none, s)
theorem writer_iff {a b c w s y} : WriterAt a b c w s y ↔ y = outWriter a b c w s := on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
def BackAt (n : String) (v : V) (w : World) (s : S) (y : R V) : Prop := (v ≠ .none → y = w.ask "os.environ[]=" [st n, v] s) ∧ (¬v ≠ .none → y = (.ok .none, s))
theorem back_iff {n v w s y} : BackAt n v w s y ↔ y = putBack n v w s := by unfold putBack; simp only [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- Everything is put back as it was; the globals are emptied when clear is true, and the builtin _ is None then. An exception here ends it at its place. -/
def RestoreAt (test stdout setTrace trace hook color c1 c2 clear : V) (w : World) (s : S) (y : R Unit) : Prop :=
  On (w.ask "sys.settrace" [trace] (s.put [(cs "sys.stdout", stdout), (cs "pdb.set_trace", setTrace)])) y fun _ s => Mine s "self.save_linecache_getlines" y fun l =>
    Step (BackAt "PYTHON_COLORS" c1 w (s.put [(cs "linecache.getlines", l), (cs "sys.displayhook", hook), (cs "_colorize.can_colorize", color)])) y fun _ s => Step (BackAt "FORCE_COLOR" c2 w s) y fun _ s =>
      (clear.truth = true → Read test "globs" w s y fun g s => On (w.ask "clear" [g] s) y fun _ s => y = (.ok (), s.put [(cs "builtins._", .none)])) ∧ (¬clear.truth = true → y = (.ok (), s))
theorem restore_iff {a b c d e f g h i w s y} : RestoreAt a b c d e f g h i w s y ↔ y = restore a b c d e f g h i w s := by
  unfold restore; simp only [bind_run, ite_run, puts_run, then_ok, ask_run, set_run]
  exact on_iff fun _ _ => mine_iff fun _ => step_iff (fun _ => back_iff) fun _ _ => step_iff (fun _ => back_iff) fun _ _ => if_iff (read_iff fun _ _ => on_iff fun _ _ => Iff.rfl) Iff.rfl
/-- What __run gives or raises is the result, when nothing is raised while things are put back. -/
def RunAt (test flags out clear : V) (w : World) (s : S) (y : R V) : Prop := Step (FlagsAt test flags w (s.put [(cs "self.test", test)])) y fun flags s => OfMod s "sys" "stdout" y fun stdout => Step (OutAt out stdout w s) y fun out s =>
  Mine s "self._fakeout" y fun fake => On (w.ask "sys.gettrace" [] (s.put [(cs "sys.stdout", fake)])) y fun trace s => OfMod s "pdb" "set_trace" y fun setTrace => On (w.ask "_OutputRedirectingPdb" [stdout] s) y fun d s =>
  Mine (s.put [(cs "self.debugger", d)]) "self.debugger" y fun d1 => On (w.ask "reset" [d1] (s.put [(cs "self.debugger", d)])) y fun _ s => Mine s "self.debugger" y fun d => Read d "set_trace" w s y fun mine s =>
  OfMod (s.put [(cs "pdb.set_trace", mine)]) "linecache" "getlines" y fun lines =>
  let s := (s.put [(cs "pdb.set_trace", mine)]).put [(cs "self.save_linecache_getlines", lines), (cs "linecache.getlines", .meth (cs "__patched_linecache_getlines"))]
  OfMod s "sys" "displayhook" y fun hook => OfMod s "sys" "__displayhook__" y fun plainHook => let s := s.put [(cs "sys.displayhook", plainHook)]
  OfMod s "_colorize" "can_colorize" y fun color => On (w.ask "os.environ.pop" [st "PYTHON_COLORS", .none] (s.put [(cs "_colorize.can_colorize", .meth (cs "no color"))])) y fun c1 s => On (w.ask "os.environ.pop" [st "FORCE_COLOR", .none] s) y fun c2 s =>
  ∀ r s1, w.ask "self._DocTestRunner__run" [test, flags, out] s = (r, s1) → Step (RestoreAt test stdout setTrace trace hook color c1 c2 clear w s1) y fun _ s => y = (r, s)
theorem finally_iff {m : R V} {f : M Unit} {P : S → R Unit → Prop} {w} {y : R V} (h : ∀ s z, P s z ↔ z = f w s) : (∀ r s1, m = (r, s1) → Step (P s1) y fun _ s => y = (r, s)) ↔ y = (match m with | (r, s) => Then (f w s) fun _ s => (r, s)) := by
  rcases m with ⟨r, s1⟩
  have k := step_iff (P := P s1) (y := y) (K := fun _ s => y = (r, s)) (k := fun _ s => (r, s)) (h s1) fun _ _ => Iff.rfl
  exact ⟨fun l => k.1 (l r s1 rfl), fun l _ _ q => by cases q; exact k.2 l⟩
theorem run_iff {a b c d w s y} : RunAt a b c d w s y ↔ y = runTest a b c d w s := by
  unfold runTest; simp only [bind_run, set_run, puts_run, then_ok, ask_run]
  exact step_iff (fun _ => flagsAt_iff) fun _ _ => ofMod_iff fun _ => step_iff (fun _ => outAt_iff) fun _ _ => mine_iff fun _ => on_iff fun _ _ => ofMod_iff fun _ => on_iff fun _ _ => mine_iff fun _ => on_iff fun _ _ => mine_iff fun _ =>
    read_iff fun _ _ => ofMod_iff fun _ => ofMod_iff fun _ => ofMod_iff fun _ => ofMod_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => finally_iff fun _ _ => restore_iff

/-! ### summarize -/
/-- Each entry of the dict has three ints. -/
def TalliesAt (s : S) : Names → R (List Tally) → Prop
  | [], y => y = (.ok [], s)
  | (n, v) :: l, y => IsTriple v s y fun f t k => IsNumber f s y fun f => IsNumber t s y fun t => IsNumber k s y fun k => Step (TalliesAt s l) y fun r s => y = (.ok ((n, f, t, k) :: r), s)
theorem tallies_iff {w s} : ∀ (l : Names) (y), TalliesAt s l y ↔ y = talliesOf l w s
  | [], _ => Iff.rfl
  | (n, v) :: l, y => by
    unfold TalliesAt talliesOf; simp only [bind_run]
    exact isTriple_iff fun _ _ _ => isNumber_iff fun _ => isNumber_iff fun _ => isNumber_iff fun _ => step_iff (fun z => tallies_iff l z) fun _ _ => Iff.rfl
/-- i with blanks before it, so that there are three characters at least -/
def Three (i : Int) (s : S) (y : R V) (K : T → Prop) : Prop := IsNumT i s y fun t => K (List.replicate (3 - t.length) 32 ++ t)
theorem three_iff {i s w} {y : R V} {K} {k : T → S → R V} (h : ∀ t, K t ↔ y = k t s) : Three i s y K ↔ y = Then (threes i w s) k := by
  unfold threes; simp only [bind_run, then_then, pure_run, then_ok]; exact isNumT_iff fun _ => h _
def Line (t : T) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := On (w.ask "print" [.str t] s) y fun _ s => K s
theorem line_iff {t w s} {y : R V} {K} {k : S → R V} (h : ∀ s, K s ↔ y = k s) : Line t w s y K ↔ y = Then (sayP t w s) fun _ s => k s := on_iff fun _ s => h s
/-- P for each, one after the other -/
def Every {α : Type} (P : α → S → R V → Prop) (y : R V) : List α → S → Prop
  | [], s => y = (.ok .none, s)
  | x :: l, s => Step (P x s) y fun _ s => Every P y l s
theorem every_iff {α : Type} {P : α → S → R V → Prop} {f : α → M V} {w y} (h : ∀ x s z, P x s z ↔ z = f x w s) : ∀ l s, Every P y l s ↔ y = eachP f l w s
  | [], _ => Iff.rfl
  | x :: l, s => by unfold Every eachP; simp only [bind_run]; exact step_iff (h x s) fun _ _ => every_iff h l _
/-- r has the entries of l in the order of their names. -/
def Sorted (l r : List Tally) : Prop := Ordered (l.map (·.1)) (r.map (·.1)) ∧ ∀ x ∈ r, x ∈ l
theorem find_name : ∀ {l : List Tally}, (l.map (·.1)).Nodup → ∀ x ∈ l, l.find? (fun z => decide (z.1 = x.1)) = some x
  | y :: l, h, x, hx => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · have : y.1 ≠ x.1 := fun e => h.1 (e ▸ List.mem_map_of_mem hx)
      rw [List.find?_cons_of_neg (by simpa using this)]; exact find_name h.2 x hx
theorem sorted_iff {l : List Tally} (h : (l.map (·.1)).Nodup) (r : List Tally) : Sorted l r ↔ r = inOrder l := by
  have back : ∀ r : List Tally, (∀ x ∈ r, x ∈ l) → (r.map (·.1)).filterMap (fun n => l.find? fun x => decide (x.1 = n)) = r := fun r => by
    induction r with
    | nil => intro _; rfl
    | cons x r ih => intro q; rw [List.map_cons, List.filterMap_cons, find_name h x (q x List.mem_cons_self)]; simp only; rw [ih fun y hy => q y (List.mem_cons_of_mem _ hy)]
  have names : ∀ ns : List T, (∀ n ∈ ns, n ∈ l.map (·.1)) → (ns.filterMap fun n => l.find? fun x => decide (x.1 = n)).map (·.1) = ns := fun ns => by
    induction ns with
    | nil => intro _; rfl
    | cons n ns ih =>
      intro q; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (q n List.mem_cons_self)
      rw [List.filterMap_cons, find_name h x hx]; simp only [List.map_cons]; rw [ih fun y hy => q y (List.mem_cons_of_mem _ hy)]
  have o : Ordered (l.map (·.1)) (Op.sortT (l.map (·.1))) := ordered_iff.2 rfl
  constructor
  · rintro ⟨h1, h2⟩; unfold inOrder; rw [← ordered_iff.1 h1]; exact (back r h2).symm
  · rintro rfl
    refine ⟨?_, fun x hx => ?_⟩
    · unfold inOrder; rw [names _ fun n hn => (List.Perm.mem_iff o.1).1 hn]; exact o
    · obtain ⟨n, _, hn⟩ := List.mem_filterMap.1 hx; exact List.mem_of_find?_eq_some hn
def Count (v : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := On (w.ask "_n_items" [v] s) y fun t s => IsText t s y fun t => K t s
theorem count_iff' {v w s} {y : R V} {K} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : Count v w s y K ↔ y = Then (countOf v w s) k := by
  unfold countOf; simp only [bind_run, ask_run, then_then]; exact on_iff fun _ _ => isText_iff fun _ => h _ _
def NoneAt (l : List Tally) (w : World) (s : S) (y : R V) : Prop := (l = [] → y = (.ok .none, s)) ∧ (¬l = [] → Count (V.list (l.map fun x => .str x.1)) w s y fun n s => Line (n ++ cs " had no tests:") w s y fun s =>
  ∀ r, Sorted l r → Every (fun x s z => z = w.ask "print" [.str (cs "    " ++ x.1)] s) y r s)
theorem noneAt_iff {l w s y} (h : (l.map (·.1)).Nodup) : NoneAt l w s y ↔ y = sayNone l w s := by
  unfold NoneAt sayNone; simp only [the_iff (sorted_iff h), bind_run, ite_run]
  exact if_iff Iff.rfl (count_iff' fun _ _ => line_iff fun _ => every_iff (f := fun x : Tally => sayP (cs "    " ++ x.1)) (fun _ _ _ => Iff.rfl) _ _)
/-- The s of a number that is not 1 -/
def Plural (i : Int) (t : T) : Prop := (i = 1 → t = []) ∧ (i ≠ 1 → t = cs "s")
theorem plural_iff (i : Int) (t : T) : Plural i t ↔ t = plural i := by unfold Plural plural; by_cases h : i = 1 <;> simp [h]
def PassedAt (c : Colors) (l : List Tally) (w : World) (s : S) (y : R V) : Prop := (l = [] → y = (.ok .none, s)) ∧ (¬l = [] → Count (V.list (l.map fun x => V.list [.str x.1, .int x.2.2.1])) w s y fun n s => Line (c.green ++ (n ++ (cs " passed all tests:" ++ c.reset))) w s y fun s =>
  ∀ r, Sorted l r → Every (fun x s z => Three x.2.2.1 s z fun n => ∀ p, Plural x.2.2.1 p → z = w.ask "print" [.str (32 :: (c.green ++ (n ++ (cs " test" ++ (p ++ (cs " in " ++ (x.1 ++ c.reset)))))))] s) y r s)
theorem passedAt_iff {c l w s y} (h : (l.map (·.1)).Nodup) : PassedAt c l w s y ↔ y = sayPassed c l w s := by
  unfold PassedAt sayPassed; simp only [the_iff (sorted_iff h), the_iff (plural_iff _), bind_run, ite_run]
  exact if_iff Iff.rfl (count_iff' fun _ _ => line_iff fun _ => every_iff (f := passedLine c) (fun _ _ _ => by unfold passedLine; rw [bind_run]; exact three_iff fun _ => Iff.rfl) _ _)
def FailedAt (c : Colors) (l : List Tally) (w : World) (s : S) (y : R V) : Prop := (l = [] → y = (.ok .none, s)) ∧ (¬l = [] → Mine s "self.DIVIDER" y fun d => Shown d w s y fun d s => Line (c.red ++ (d ++ c.reset)) w s y fun s =>
  Count (V.list (l.map fun x => V.list [.str x.1, V.list [.int x.2.1, .int x.2.2.1, .int x.2.2.2]])) w s y fun n s => Line (n ++ cs " had failures:") w s y fun s =>
  ∀ r, Sorted l r → Every (fun x s z => Three x.2.1 s z fun a => Three x.2.2.1 s z fun b => z = w.ask "print" [.str (32 :: (a ++ (cs " of " ++ (b ++ (cs " in " ++ x.1)))))] s) y r s)
theorem failedAt_iff {c l w s y} (h : (l.map (·.1)).Nodup) : FailedAt c l w s y ↔ y = sayFailed c l w s := by
  unfold FailedAt sayFailed; simp only [the_iff (sorted_iff h), bind_run, ite_run]
  exact if_iff Iff.rfl (mine_iff fun _ => shown_iff fun _ _ => line_iff fun _ => count_iff' fun _ _ => line_iff fun _ => every_iff (f := failedLine) (fun _ _ _ => by unfold failedLine; simp only [bind_run]; exact three_iff fun _ => three_iff fun _ => Iff.rfl) _ _)
def TotalsAt (c : Colors) (tries failures : Int) (w : World) (s : S) (y : R V) : Prop := IsNumT tries s y fun t => Mine s "self._stats" y fun d => Count d w s y fun n s => ∀ p, Plural tries p → Line (t ++ (cs " test" ++ (p ++ (cs " in " ++ (n ++ cs "."))))) w s y fun s =>
  (failures ≠ 0 → IsNumT failures s y fun f => IsNumT (tries - failures) s y fun q => y = w.ask "print" [.str (c.green ++ (q ++ (cs " passed" ++ (c.reset ++ ((cs " and " ++ (c.red ++ (f ++ (cs " failed" ++ c.reset)))) ++ cs ".")))))] s) ∧
  (¬failures ≠ 0 → IsNumT (tries - failures) s y fun q => y = w.ask "print" [.str (c.green ++ (q ++ (cs " passed" ++ (c.reset ++ ([] ++ cs ".")))))] s)
theorem totals_iff {c t f w s y} : TotalsAt c t f w s y ↔ y = sayTotals c t f w s := by
  unfold TotalsAt sayTotals; simp only [the_iff (plural_iff _), bind_run, ite_run, then_ite, then_then, pure_run, then_ok]
  exact isNumT_iff fun _ => mine_iff fun _ => count_iff' fun _ _ => line_iff fun _ => if_iff (isNumT_iff fun _ => isNumT_iff fun _ => Iff.rfl) (isNumT_iff fun _ => Iff.rfl)
def EndAt (c : Colors) (verbose : V) (failures skips : Int) (w : World) (s : S) (y : R V) : Prop := (failures ≠ 0 → IsNumT failures s y fun f => ∀ p, Plural failures p →
    (skips ≠ 0 → IsNumT skips s y fun k => ∀ q, Plural skips q → y = w.ask "print" [.str (c.boldRed ++ (cs "***Test Failed*** " ++ (f ++ (cs " failure" ++ (p ++ (c.reset ++ ((cs " and " ++ (c.yellow ++ (k ++ (cs " skipped test" ++ (q ++ c.reset))))) ++ cs ".")))))))] s) ∧
    (¬skips ≠ 0 → y = w.ask "print" [.str (c.boldRed ++ (cs "***Test Failed*** " ++ (f ++ (cs " failure" ++ (p ++ (c.reset ++ ([] ++ cs ".")))))))] s)) ∧
  (¬failures ≠ 0 → (verbose.truth = true → y = w.ask "print" [.str (c.boldGreen ++ (cs "Test passed." ++ c.reset))] s) ∧ (¬verbose.truth = true → y = (.ok .none, s)))
theorem end_iff {c v f k w s y} : EndAt c v f k w s y ↔ y = sayEnd c v f k w s := by
  unfold EndAt sayEnd; simp only [the_iff (plural_iff _), bind_run, ite_run, then_ite, then_then, pure_run, then_ok]
  exact if_iff (isNumT_iff fun _ => if_iff (isNumT_iff fun _ => Iff.rfl) Iff.rfl) (if_iff Iff.rfl Iff.rfl)
def ColorsAt (w : World) (s : S) (y : R Colors) : Prop := On (w.ask "_colorize.get_colors" [] s) y fun a s => Read a "BOLD_GREEN" w s y fun v s => IsText v s y fun bg => Read a "BOLD_RED" w s y fun v s => IsText v s y fun br => Read a "GREEN" w s y fun v s => IsText v s y fun g =>
  Read a "RED" w s y fun v s => IsText v s y fun r => Read a "RESET" w s y fun v s => IsText v s y fun z => Read a "YELLOW" w s y fun v s => IsText v s y fun t => y = (.ok ⟨bg, br, g, r, z, t⟩, s)
theorem colors_iff {w s y} : ColorsAt w s y ↔ y = colorsM w s := by
  unfold colorsM; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => read_iff fun _ _ => isText_iff fun _ => read_iff fun _ _ => isText_iff fun _ => read_iff fun _ _ => isText_iff fun _ => read_iff fun _ _ => isText_iff fun _ => read_iff fun _ _ => isText_iff fun _ => read_iff fun _ _ => isText_iff fun _ => Iff.rfl
/-- P when verbose is true -/
def When (verbose : V) (P : R V → Prop) (s : S) (z : R V) : Prop := (verbose.truth = true → P z) ∧ (¬verbose.truth = true → z = (.ok .none, s))
theorem when_iff {v P s z w} {m : M V} (h : ∀ z, P z ↔ z = m w s) : When v P s z ↔ z = (if v.truth = true then m else return .none) w s := by rw [ite_run]; exact if_iff (h z) Iff.rfl
def SummaryAt (verbose : V) (w : World) (s : S) (y : R V) : Prop := Step (fun z : R V => (verbose = .none → Mine s "self._verbose" z fun v => z = (.ok v, s)) ∧ (¬verbose = .none → z = (.ok verbose, s))) y fun verbose s =>
  Mine s "self._stats" y fun d => IsDict d s y fun d => Step (TalliesAt s d) y fun l s => ((¬∀ x ∈ l, x.2.1 ≤ x.2.2.1) → y = (.error (builtinX "AssertionError" []), s)) ∧ (¬(¬∀ x ∈ l, x.2.1 ≤ x.2.2.1) →
    Step (ColorsAt w s) y fun c s => Step (When verbose (NoneAt (l.filter fun x => x.2.2.1 = 0) w s) s) y fun _ s => Step (When verbose (PassedAt c (l.filter fun x => x.2.2.1 ≠ 0 ∧ x.2.1 = 0) w s) s) y fun _ s =>
    Step (FailedAt c (l.filter fun x => x.2.2.1 ≠ 0 ∧ x.2.1 ≠ 0) w s) y fun _ s => Step (When verbose (TotalsAt c (l.map (·.2.2.1)).sum (l.map (·.2.1)).sum w s) s) y fun _ s =>
    Step (EndAt c verbose (l.map (·.2.1)).sum (l.map (·.2.2.2)).sum w s) y fun _ s => y = w.ask "TestResults" [.int (l.map (·.2.1)).sum, .int (l.map (·.2.2.1)).sum] s [(cs "skipped", .int (l.map (·.2.2.2)).sum)])
theorem step_iff3 {α β : Type} {P : R α → Prop} {y : R β} {K} {r : R α} {k : α → S → R β} (h1 : ∀ x, P x ↔ x = r) (h : ∀ a s, r = (.ok a, s) → (K a s ↔ y = k a s)) : Step P y K ↔ y = Then r k := by
  rcases r with ⟨e | a, s⟩
  · exact ⟨fun l => (l _ ((h1 _).2 rfl)).1 e s rfl, fun l x hx => by rw [(h1 x).1 hx]; exact ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩
  · exact ⟨fun l => (h a s rfl).1 ((l _ ((h1 _).2 rfl)).2 a s rfl), fun l x hx => by rw [(h1 x).1 hx]; exact ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (h a s rfl).2 l⟩⟩
theorem tallies_names {w} : ∀ (l : Names) (s s2 : S) (r : List Tally), talliesOf l w s = (.ok r, s2) → r.map (·.1) = l.map (·.1)
  | [], _, _, _, h => by cases h; rfl
  | (n, v) :: l, s, s2, r, h => by
    have y := (tallies_iff (w := w) (s := s) ((n, v) :: l) _).2 rfl
    rw [h] at y; unfold TalliesAt at y
    by_cases q : ∃ a b c, v = V.list [a, b, c]
    · obtain ⟨a, b, c, rfl⟩ := q
      have y := y.1 a b c rfl
      by_cases q : ∃ i, a = .int i
      · obtain ⟨i, rfl⟩ := q; have y := y.1 i rfl
        by_cases q : ∃ i, b = .int i
        · obtain ⟨j, rfl⟩ := q; have y := y.1 j rfl
          by_cases q : ∃ i, c = .int i
          · obtain ⟨k, rfl⟩ := q; have y := y.1 k rfl
            have y := y _ ((tallies_iff (w := w) l _).2 rfl)
            rcases hr : talliesOf l w s with ⟨e | r2, s3⟩
            · rw [hr] at y; cases y.1 e s3 rfl
            · rw [hr] at y; cases y.2 r2 s3 rfl
              rw [List.map_cons, List.map_cons, tallies_names l _ _ r2 hr]
          · cases y.2 fun t e => q ⟨t, e⟩
        · cases y.2 fun t e => q ⟨t, e⟩
      · cases y.2 fun t e => q ⟨t, e⟩
    · cases y.2 fun a b c e => q ⟨a, b, c, e⟩
theorem filter_names {l : List Tally} (h : (l.map (·.1)).Nodup) (p : Tally → Bool) : ((l.filter p).map (·.1)).Nodup := List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h
theorem summary_iff {v w s y} : SummaryAt v w s y ↔ y = summarize v w s := by
  unfold summarize; simp only [bind_run]
  refine step_iff (fun _ => by rw [ite_run]; exact if_iff ((mine_iff (k := fun v s => (.ok v, s)) fun _ => Iff.rfl).trans (iff_of_eq (congrArg _ (by rcases rn "self._verbose" w s with ⟨_ | _, _⟩ <;> rfl)))) Iff.rfl) fun v s => ?_
  refine mine_iff fun _ => isDict_iff fun d hd => step_iff3 (fun _ => tallies_iff d _) fun l s2 hl => ?_
  have hn : (l.map (·.1)).Nodup := by rw [tallies_names d _ _ _ hl]; exact hd
  have e : (¬∀ x ∈ l, x.2.1 ≤ x.2.2.1) ↔ (l.all fun x => decide (x.2.1 ≤ x.2.2.1)) = false := by rw [← Bool.not_eq_true, List.all_eq_true]; simp only [decide_eq_true_eq]
  simp only [e, ite_run, bind_run, ask_run]
  exact if_iff Iff.rfl (step_iff (fun _ => colors_iff) fun _ _ => step_iff (fun _ => (when_iff fun _ => noneAt_iff (filter_names hn _)).trans (by rw [ite_run])) fun _ _ => step_iff (fun _ => (when_iff fun _ => passedAt_iff (filter_names hn _)).trans (by rw [ite_run])) fun _ _ =>
    step_iff (fun _ => failedAt_iff (filter_names hn _)) fun _ _ => step_iff (fun _ => (when_iff fun _ => totals_iff).trans (by rw [ite_run])) fun _ _ => step_iff (fun _ => end_iff) fun _ _ => Iff.rfl)
end PyLean.TextLibs.Pdb.Out.Dt
