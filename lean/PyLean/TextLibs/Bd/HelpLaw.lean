import PyLean.TextLibs.Bd.StepWrong

/-! The helpers of Lib/bdb.py on their own, more wrong functions, and the statements of the registry -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Bd

open PyLean PyLean.CoreLibs.Cli

/-! ### _add_to_breaks and _prune_breaks -/
/-- The line goes to the end of those of its file, if it is not there. -/
def AddLaw (p : T → Int → W → W) : Prop := ∀ f l w, ∃ b, p f l w = { w with breaks := b } ∧ ∀ g, dget g b = if g = f then some (if l ∈ linesOf w f then linesOf w f else linesOf w f ++ [l]) else dget g w.breaks
theorem addLaw_proven : AddLaw addToBreaks := fun f l w => ⟨_, rfl, fun g => dget_dset _ _ _ _⟩
/-- For any lists, also those that do not agree. A file that is no key: KeyError. The place has breakpoints: only a file without lines goes. It has none: its line goes, and the file when it was the last one; ValueError when the line is not there. -/
def PruneLaw (p : T → Int → W → R Unit) : Prop := ∀ (f : T) (l : Int) (w : W), (w.breaks.map (·.1)).Nodup →
  (dget f w.breaks = none → p f l w = (.error ⟨"KeyError", [.s f]⟩, w)) ∧
  ∀ ls, dget f w.breaks = some ls →
    (dget (f, l) w.bplist ≠ none → ls ≠ [] → p f l w = (.ok (), w)) ∧
    (dget (f, l) w.bplist = none → l ∉ ls → p f l w = (.error ⟨"ValueError", [.s (cs "list.remove(x): x not in list")]⟩, w)) ∧
    ((dget (f, l) w.bplist ≠ none ∧ ls = [] ∨ dget (f, l) w.bplist = none ∧ l ∈ ls) → ∃ b, p f l w = (.ok (), { w with breaks := b }) ∧ ∀ g, dget g b = if g = f then (if ls.erase l = [] then none else some (ls.erase l)) else dget g w.breaks)
theorem pruneLaw_proven : PruneLaw prune := by
  intro f l w nd
  refine ⟨fun h => ?_, fun ls h => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩⟩
  · unfold prune
    cases h1 : dget (f, l) w.bplist <;> simp [h, bnd, keyF]
  · unfold prune
    cases h3 : dget (f, l) w.bplist with
    | none => exact absurd h3 h1
    | some x => simp [h, bnd, h2]
  · unfold prune; simp [h, h1, bnd, h2, err]
  · rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h2
      refine ⟨ddel f w.breaks, ?_, fun g => by rw [dget_ddel _ _ nd]; simp⟩
      unfold prune
      cases h3 : dget (f, l) w.bplist with
      | none => exact absurd h3 h1
      | some x => simp [h, bnd]
    · have e : dget f (dset f (ls.erase l) w.breaks) = some (ls.erase l) := by rw [dget_dset, if_pos rfl]
      by_cases h3 : ls.erase l = []
      · refine ⟨ddel f (dset f (ls.erase l) w.breaks), ?_, fun g => ?_⟩
        · unfold prune; simp only [h1, h, bnd, h2, not_true_eq_false, if_false, e]; rw [if_pos h3]
        · rw [dget_ddel _ _ (nodup_dset _ _ nd), dget_dset, if_pos h3]; split <;> rfl
      · refine ⟨dset f (ls.erase l) w.breaks, ?_, fun g => ?_⟩
        · unfold prune; simp only [h1, h, bnd, h2, not_true_eq_false, if_false, e]; rw [if_neg h3]
        · rw [dget_dset, if_neg h3]
theorem add_wrong1 : ¬AddLaw fun f l w => { w with breaks := dset f (linesOf w f ++ [l]) w.breaks } := fun L => by
  obtain ⟨b, e, h⟩ := L fA 1 wA
  have h := h fA
  have e2 : b = dset fA (linesOf wA fA ++ [1]) wA.breaks := (congrArg W.breaks e).symm
  rw [e2] at h; revert h; decide +kernel
theorem add_wrong2 : ¬AddLaw fun f l w => { w with breaks := dset f [l] w.breaks } := fun L => by
  obtain ⟨b, e, h⟩ := L fA 7 wA
  have h := h fA
  have e2 : b = dset fA [7] wA.breaks := (congrArg W.breaks e).symm
  rw [e2] at h; revert h; decide +kernel
theorem add_wrong3 : ¬AddLaw fun f l w => { w with breaks := dset f (l :: (linesOf w f).erase l) w.breaks } := fun L => by
  obtain ⟨b, e, h⟩ := L fA 7 wA
  have h := h fA
  have e2 : b = dset fA (7 :: (linesOf wA fA).erase 7) wA.breaks := (congrArg W.breaks e).symm
  rw [e2] at h; revert h; decide +kernel
/-- b.py:1 is among the breaks, and has no breakpoint any more -/
def wP : W := { breaks := [(fA, [1, 2]), (fB, [1])], bplist := [((fA, 1), [0])] }
theorem pruneT {p} (L : PruneLaw p) : (match (p fB 1 wP) with | (.ok _, w) => (dget fB w.breaks).isNone && dget fA w.breaks == some [1, 2] | _ => false) = true ∧ (match (p fA 1 wP).1 with | .ok _ => dget fA (p fA 1 wP).2.breaks == some [1, 2] | _ => false) = true := by
  have a := ((L fB 1 wP (by decide)).2 [1] (by decide +kernel)).2.2 (.inr ⟨by decide +kernel, by decide⟩)
  have b := ((L fA 1 wP (by decide)).2 [1, 2] (by decide +kernel)).1 (by decide +kernel) (by decide)
  obtain ⟨x, e, h⟩ := a
  rw [e, b]
  refine ⟨?_, by decide +kernel⟩
  have h1 := h fB; have h2 := h fA
  dsimp only; rw [h1, h2]; decide +kernel
/-- a file without lines stays -/
theorem prune_wrong1 : ¬PruneLaw fun f l w => (.ok (), { w with breaks := dset f ((linesOf w f).erase l) w.breaks }) := fun L => by have := (pruneT L).1; revert this; decide +kernel
/-- the line goes though it has breakpoints -/
theorem prune_wrong2 : ¬PruneLaw fun f l w => prune f l { w with bplist := [] } := fun L => by have := (pruneT L).2; revert this; decide +kernel
theorem prune_wrong3 : ¬PruneLaw fun f l w => (.ok (), w) := fun L => by have := (pruneT L).1; revert this; decide +kernel

/-! ### _set_stopinfo, _set_trace_opcodes, _set_caller_tracefunc -/
def InfoLaw (p : Option Nat → Option Nat → Int → Bool → Option Nat → Option Int → W → W) (q : Bool → W → W) (r : Nat → W → W) : Prop := ∀ w, Older w →
  (∀ sf rf sl op cf cl, Stops w (p sf rf sl op cf cl w) sf rf sl op cf cl) ∧
  (∀ b, (b = w.opcodes → q b w = w) ∧ (b ≠ w.opcodes → Frames { w with opcodes := b } (q b w) (Till w w.bot w.enter) fun x => { x with ops := b })) ∧ ∀ f, CallerTraced f w (r f w)
theorem infoLaw_proven : InfoLaw setStop setTraceOpcodes setCaller := by
  refine fun w O => ⟨fun _ _ _ _ _ _ => setStop_ok O .., fun b => ⟨fun h => by unfold setTraceOpcodes; rw [if_neg (by simp [h])], fun h => ?_⟩, fun f => setCaller_ok f w⟩
  unfold setTraceOpcodes; rw [if_pos h]
  obtain ⟨F, e, H⟩ := opsFrames_ok b (fuel w.enter) w.enter { w with opcodes := b } O (Nat.le_refl _)
  refine ⟨F, e, fun g => ?_⟩
  have u : Till { w with opcodes := b } w.bot w.enter g ↔ Till w w.bot w.enter g := till_congr rfl
  have H := H g
  rw [u] at H; exact H
/-- quitting stays -/
theorem info_wrong1 : ¬InfoLaw (fun sf rf sl op cf cl w => { setStop sf rf sl op cf cl w with quitting := w.quitting }) setTraceOpcodes setCaller := fun L => by
  have := stopsT ((L { start with quitting := true } older_start).1 none none 0 false none none) rfl; exact absurd this (by decide +kernel)
theorem opsT {p q r} (L : InfoLaw p q r) : [0, 1, 2].map (fun f => ((q true { start with bot := some 1 }).fr f).ops) = [false, true, true] := by
  obtain ⟨F, e, H⟩ := ((L { start with bot := some 1 } older_start).2.1 true).2 (by decide)
  have h0 := (H 0).2 (by
    intro h
    cases h with
    | back _ _ h1 h => cases h with
      | back _ _ h2 h => exact absurd rfl h2)
  have h1 := (H 1).1 (.back _ _ (by decide) (.here 1))
  have h2 := (H 2).1 (.here 2)
  rw [e]; show [(F 0).ops, (F 1).ops, (F 2).ops] = _
  rw [h0, h1, h2]; decide +kernel
/-- the frame of the event only -/
theorem info_wrong2 : ¬InfoLaw setStop (fun b w => match w.enter with | some f => { w with opcodes := b }.setFr f fun x => { x with ops := b } | none => w) setCaller := fun L => by have := opsT L; revert this; decide +kernel
/-- above the bottom frame too -/
theorem info_wrong3 : ¬InfoLaw setStop (fun b w => { setTraceOpcodes b { w with bot := none } with bot := w.bot }) setCaller := fun L => by have := opsT L; revert this; decide +kernel
theorem callerT {p q r} (L : InfoLaw p q r) : ((r 2 start).fr 1).trace = true ∧ ((r 1 start).fr 0).trace = false := by
  obtain ⟨F, e, H⟩ := (L start older_start).2.2 2
  obtain ⟨G, e2, K⟩ := (L start older_start).2.2 1
  refine ⟨by rw [e]; show (F 1).trace = true; rw [(H 1).1 ⟨rfl, rfl, by decide⟩], by rw [e2]; show (G 0).trace = false; rw [(K 0).2 fun h => h.2.2 rfl]; rfl⟩
/-- the bottom frame too -/
theorem info_wrong4 : ¬InfoLaw setStop setTraceOpcodes (fun f w => { setCaller f { w with bot := none } with bot := w.bot }) := fun L => by have := (callerT L).2; revert this; decide +kernel
theorem info_wrong5 : ¬InfoLaw setStop setTraceOpcodes (fun f w => w) := fun L => by have := (callerT L).1; revert this; decide +kernel

/-! ### More wrong functions -/
theorem canonT {p} (L : CanonicLaw p) : (p (cs "b.py") { cwd := cs "/d" }).1 = cs "/d/b.py" ∧ (p (cs "<x>") {}).1 = cs "<x>" ∧ (p (cs "b.py") { cwd := cs "/d", cache := [(cs "b.py", cs "/old/b.py")] }).1 = cs "/old/b.py" := by
  have na : ¬∃ m, cs "b.py" = cs "<" ++ m ++ cs ">" := fun h => absurd ((angle_iff _).2 h) (by decide)
  refine ⟨?_, by rw [(L (cs "<x>") {}).1 ⟨cs "x", by decide⟩], by rw [((L (cs "b.py") { cwd := cs "/d", cache := [(cs "b.py", cs "/old/b.py")] }).2 na).1 (cs "/old/b.py") (by decide +kernel) (by decide)]⟩
  rw [(((L (cs "b.py") { cwd := cs "/d" }).2 na).2 rfl).1]; decide +kernel
/-- the name that was kept is not looked at -/
theorem canon_wrong1 : ¬CanonicLaw fun f w => canonic f { w with cache := [] } := fun L => by have := (canonT L).2.2; revert this; decide +kernel
/-- names in angle brackets are files too -/
theorem canon_wrong2 : ¬CanonicLaw fun f w => (abspath w.cwd f, w) := fun L => by have := (canonT L).2.1; revert this; decide +kernel
theorem canon_wrong3 : ¬CanonicLaw fun f w => (f, w) := fun L => by have := (canonT L).1; revert this; decide +kernel
theorem any_wrong1 : ¬AnyLaw breakAnywhere (fun l c => decide (l ∈ c.lines)) := fun L => by
  have := (L.2 1 { codeA with first := 2 }).1 rfl; revert this; decide
def w9 : W := { wA with breaks := [(fA, [9])] }
theorem anyT {p q} (L : AnyLaw p q) : (p 1 wA).1 = true ∧ (p 3 w9).1 = false := by
  obtain ⟨b, w1, e, _, h⟩ := L.1 1 wA
  obtain ⟨b2, w2, e2, _, h2⟩ := L.1 3 w9
  have n1 : name wA (wA.fr 1).code.file = fA := by decide +kernel
  have n2 : name w9 (w9.fr 3).code.file = fA := by decide +kernel
  refine ⟨by rw [e]; exact h.2 ⟨1, by rw [n1]; decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  rw [e2]
  cases b2 with
  | false => rfl
  | true =>
    obtain ⟨l, h3, _, h4⟩ := h2.1 rfl
    have h3 : l ∈ linesOf w9 fA := by rw [← n2]; exact h3
    have : l = 9 := by 
      have e : linesOf w9 fA = [9] := by decide +kernel
      rw [e] at h3; simpa using h3
    subst this; exact absurd h4 (by decide +kernel)
/-- any breakpoint in the file will do -/
theorem any_wrong2 : ¬AnyLaw (fun f w => ((dget (name w (w.fr f).code.file) w.breaks).isSome, w)) linenoIn := fun L => by have := (anyT L).2; revert this; decide +kernel
/-- the line of the frame only -/
theorem any_wrong3 : ¬AnyLaw (fun f w => (decide ((w.fr f).line ∈ linesOf w (name w (w.fr f).code.file) ∧ (w.fr f).line = 1), w)) linenoIn := fun L => by have := (anyT L).1; revert this; decide +kernel
theorem ev_wrong1 : ¬EvLaw (fun w => say .disable w) restartEv := fun L => by have := congrArg W.log ((L {}).1 rfl).1; revert this; decide
theorem ev_wrong2 : ¬EvLaw disableEv id := fun L => by have := congrArg W.log ((L { mon := true }).2 rfl).2; revert this; decide
theorem ev_wrong3 : ¬EvLaw restartEv disableEv := fun L => by have := congrArg W.log ((L { mon := true }).2 rfl).1; revert this; decide
theorem numT {p} (L : NumberLaw p) (r) (h : getByNumber (.int (-1)) wA = .ok r) : p (.int (-1)) wA = .ok 3 := by
  have hl : wA.bynum.length = 5 := by decide +kernel
  have hb : wA.bynum[4]? = some (some 3) := by decide +kernel
  have R := L (.int (-1)) wA
  generalize hz : p (.int (-1)) wA = z at R
  generalize hq : Num.int (-1) = q at R
  cases R with
  | empty h => subst hq; exact absurd h (by decide)
  | nonum t h1 => subst h1; cases hq
  | out n _ h1 h3 => subst hq; cases h1; rw [hl] at h3; omega
  | gone n k _ h1 h3 h4 => subst hq; cases h1; rw [hl] at h3; have : k = 4 := by omega
                           subst this; rw [hb] at h4; cases h4
  | bp n k i _ h1 h3 h4 => subst hq; cases h1; rw [hl] at h3; have : k = 4 := by omega
                           subst this; rw [hb] at h4; cases h4; rfl
def isAt (r : Except T Nat) (n : Nat) : Bool := match r with | .ok m => m == n | .error _ => false
theorem numT2 {p} (L : NumberLaw p) : isAt (p (.int (-1)) wA) 3 = true := by
  have h : isAt (getByNumber (.int (-1)) wA) 3 = true := by decide +kernel
  cases hr : getByNumber (.int (-1)) wA with
  | error e => rw [hr] at h; cases h
  | ok r => rw [numT L r hr]; rfl
/-- a negative number is out of range -/
theorem number_wrong1 : ¬NumberLaw fun a w => match a.toInt with | some n => if n < 0 then .error (sayNum (cs "Breakpoint number ") n (cs " out of range")) else getByNumber a w | none => getByNumber a w := fun L => by have := numT2 L; revert this; decide +kernel
theorem long_not_said (k : Int) (hk : Long k) (h0 : k ≠ 0) (m : T) (hm : cs "Breakpoint number " ++ num k ++ cs " out of range" = m) : ¬Reads {} (.int k) (.error m) := fun R => by
  have ne : ∀ t, cs "Breakpoint " ++ t ≠ cs limitMsg := fun t h => by have := congrArg (·.head?) h; revert this; simp [cs, limitMsg]
  have ap : cs "Breakpoint number " ++ num k ++ cs " out of range" = cs "Breakpoint " ++ (cs "number " ++ num k ++ cs " out of range") := by rw [show cs "Breakpoint number " = cs "Breakpoint " ++ cs "number " by decide]; simp only [List.append_assoc]
  rw [ap] at hm; clear ap
  generalize hr : (Except.error m : Except T Nat) = r at R
  cases R with
  | empty h => rcases h with h | h | h
               · cases h
               · cases h
               · exact h0 (Num.int.inj h)
  | nonum t h1 => cases h1
  | out n _ h2 => have h2 : k = n := Option.some.inj h2
                  rw [← h2, if_pos hk] at hr; exact ne _ (hm.trans (Except.error.inj hr))
  | gone n _ _ h2 => have h2 : k = n := Option.some.inj h2
                     rw [← h2, if_pos hk] at hr; exact ne _ (hm.trans (Except.error.inj hr))
  | bp => cases hr
/-- a number of any length is written into the text -/
theorem number_wrong4 : ¬NumberLaw fun a w => match a with | .int n => if (w.bynum.length : Int) ≤ n then .error (cs "Breakpoint number " ++ num n ++ cs " out of range") else getByNumber a w | _ => getByNumber a w := fun L => by
  have R := L (.int (10 ^ 4300)) {}
  try dsimp only at R
  rw [if_pos (by decide +kernel)] at R
  exact long_not_said _ (by decide +kernel) (by decide +kernel) _ rfl R
theorem number_wrong2 : ¬NumberLaw fun a w => .ok 0 := fun L => by have := numT2 L; revert this; decide +kernel
theorem reads_falsy {w a r} (h : Num.falsy a = true) (R : Reads w a r) : r = .error (cs "Breakpoint number expected") := by
  cases R with
  | empty _ => rfl
  | nonum t h1 h2 => subst h1; cases t with | nil => exact absurd rfl h2 | cons a b => cases h
  | out n h1 => rw [h] at h1; exact absurd h1 (by decide)
  | gone n k h1 => rw [h] at h1; exact absurd h1 (by decide)
  | bp n k i h1 => rw [h] at h1; exact absurd h1 (by decide)
/-- 0 is the entry None at the front, one that was deleted -/
theorem number_wrong3 : ¬NumberLaw fun a w => if a = .int 0 then .error (cs "Breakpoint 0 already deleted") else getByNumber a w := fun L => by
  have := reads_falsy (by decide) (L (.int 0) {})
  dsimp only at this; rw [if_pos rfl] at this
  exact absurd (Except.error.inj this) (by decide)
/-- What a new breakpoint is, and what deleteMe leaves -/
theorem makeT {mk del} (L : MakeLaw mk del) : ((mk fA 1 false none none wA).2.bp 4).number = 5 ∧ atKey (mk fA 1 false none none wA).2 (fA, 1) = [0, 1, 4] ∧ (del 0 wA).2.bynum = [none, none, some 1, some 2, some 3] := by
  obtain ⟨d, w1, e, e1, _, A⟩ := (L wA own_A.1.cls).1 fA 1 false none none
  obtain ⟨w2, e2, K⟩ := (L wA own_A.1.cls).2 0 (by decide +kernel)
  rw [e, e2]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact (show (updN wA.bp wA.top (fun _ => fresh wA fA 1 false none none) 4).number = 5 by decide +kernel)
  · exact (A _).trans (by rw [if_pos rfl]; exact (show atKey wA (fA, 1) ++ [wA.top] = [0, 1, 4] by decide +kernel))
  · obtain ⟨d2, rfl, _⟩ := K; exact (show kill (fun j => j == 0) wA.bynum = _ by decide +kernel)
theorem make_wrong1 : ¬MakeLaw (fun f l t c u w => match mkBp f l t c u w with | (i, x) => (i, x.setBp i fun b => { b with number := b.number - 1 })) deleteMe := fun L => by have := (makeT L).1; revert this; decide +kernel
/-- not in the list by numbers -/
theorem make_wrong2 : ¬MakeLaw (fun f l t c u w => match mkBp f l t c u w with | (i, x) => (i, { x with bynum := w.bynum })) deleteMe := fun L => by have := (makeT L).2.1; revert this; decide +kernel
/-- the numbers move up -/
theorem make_wrong3 : ¬MakeLaw mkBp (fun i w => match deleteMe i w with | (r, x) => (r, { x with bynum := none :: x.bynum.filter (·.isSome) })) := fun L => by have := (makeT L).2.2; revert this; decide +kernel
theorem plain_wrong1 : ¬PlainLaw user0 doClear0 (fun i w => w.setBp i fun b => { b with enabled := true, hits := 0 }) disable clearBreakpoints := fun L => by
  obtain ⟨B, e, h, _⟩ := ((L { bp := fun _ => b12 }).2.2.1 0).1
  have : B 0 = { b12 with enabled := true, hits := 0 } := (congrFun (congrArg W.bp e) 0).symm
  rw [this] at h; revert h; decide
theorem plain_wrong2 : ¬PlainLaw user0 (fun _ w => (.ok (), w)) enable disable clearBreakpoints := fun L => by have := congrArg Prod.fst ((L {}).2.1 []); cases this
/-- the numbers go on -/
theorem plain_wrong3 : ¬PlainLaw user0 doClear0 enable disable (fun w => { clearBreakpoints w with next := w.next }) := fun L => by have := congrArg W.next (L { next := 4 }).2.2.2; revert this; decide

/-! ### break_here: the law leaves one function -/
/-- a.py:2 has breakpoint 2, a temporary one with number 3: frame 1 is there. do_clear of Bdb raises. -/
theorem breakT {p} (L : BreakLaw p) : (match (p (fun _ => .yes) doClear0 1 wA).1 with | .error e => e.cls == "NotImplementedError" | _ => false) = true ∧ (p (fun _ => .yes) doClear0 1 wA).2.current = some 3 := by
  obtain ⟨w1, w2, a, N, Wk, e⟩ := L (fun _ => .yes) doClear0 1 wA own_A.1
  have sp : spot wA 1 = [2] := by decide +kernel
  rw [sp] at Wk
  obtain ⟨c, rfl, _⟩ := N
  have h1 : ({ wA with cache := c } : W).bp 2 = { file := fA, line := 2, temp := true, number := 3 } := (show wA.bp 2 = _ by decide +kernel)
  have hx : wA.fr 1 = { (wA.fr 1) with line := 2 } := by decide +kernel
  have st : One (fun _ => .yes) (wA.fr 1) (({ wA with cache := c } : W).bp 2) (hit (({ wA with cache := c } : W).bp 2) (wA.fr 1)) (some true) := by
    refine .stop ?_ ?_ ?_ ?_
    · rw [h1]
    · rw [h1]; exact .inl ⟨.inl rfl, by rw [hx]⟩
    · rw [h1]; exact .inl rfl
    · rw [h1]; decide
  obtain ⟨rfl, rfl⟩ := walk_det Wk (.stop _ 2 [] _ true st)
  have hb : ∀ X : W, (X.setBp 2 fun _ => hit (({ wA with cache := c } : W).bp 2) (wA.fr 1)).bp 2 = hit { file := fA, line := 2, temp := true, number := 3 } (wA.fr 1) := fun X => by unfold W.setBp updN; dsimp only; rw [if_pos rfl]; exact congrArg (fun b => hit b (wA.fr 1)) h1
  have ht : (hit { file := fA, line := 2, temp := true, number := 3 } (wA.fr 1)).temp = true := rfl
  have hn : (hit { file := fA, line := 2, temp := true, number := 3 } (wA.fr 1)).number = 3 := rfl
  rw [e]
  dsimp only
  rw [hb, if_pos ⟨rfl, ht⟩, if_neg (by rw [hn]; decide +kernel)]
  exact ⟨rfl, congrArg some hn⟩
/-- a temporary one is not cleared -/
theorem break_wrong1 : ¬BreakLaw fun ev _ => breakHere ev fun _ w => (.ok (), w) := fun L => by have := (breakT L).1; revert this; decide +kernel
/-- its number is not kept -/
theorem break_wrong2 : ¬BreakLaw fun ev dc f w => match breakHere ev dc f w with | (r, x) => (r, { x with current := none }) := fun L => by have := (breakT L).2; revert this; decide +kernel
/-- only breakpoints of the first line of the code -/
theorem break_wrong3 : ¬BreakLaw fun ev dc f w => breakHere ev dc f (w.setFr f fun x => { x with line := x.code.first }) := fun L => by have := (breakT L).2; revert this; decide +kernel

/-! ### The statements of the registry -/
def BreakpointHere : Prop := MakeLaw mkBp deleteMe ∧ PlainLaw user0 doClear0 enable disable clearBreakpoints ∧ FormatLaw bpformat bpstr
theorem breakpointHere : BreakpointHere := ⟨makeLaw_proven, plainLaw_proven, formatLaw_proven⟩
def SetHere : Prop := SetLaw setBreak ∧ CanonicLaw canonic ∧ AnyLaw breakAnywhere linenoIn ∧ AddLaw addToBreaks ∧ LoadLaw loadBreaks
theorem setHere : SetHere := ⟨setLaw_proven, canonicLaw_proven, anyLaw_proven, addLaw_proven, loadLaw_proven⟩
def ClearHere : Prop := ClearLaw clearBreak ∧ NumberLaw getByNumber ∧ ClearNumLaw clearByNumber ∧ ClearFileLaw clearFile ∧ ClearAllLaw clearAll ∧ PruneLaw prune
theorem clearHere : ClearHere := ⟨clearLaw_proven, numberLaw_proven, clearNumLaw_proven, clearFileLaw_proven, clearAllLaw_proven, pruneLaw_proven⟩
def GetHere : Prop := GetLaw getBreak getBreaks getFileBreaks getAllBreaks
theorem getHere : GetHere := getLaw_proven
def EffectiveHere : Prop := CheckLaw checkfuncname ∧ EffectiveLaw effective ∧ BreakLaw breakHere
theorem effectiveHere : EffectiveHere := ⟨checkLaw_proven, effectiveLaw_proven, breakLaw_proven⟩
def CommandHere : Prop := StopLaw stopHere skipped ∧ CommandLaw setUntil setStep setStepinstr setNext setReturn ∧ ContinueLaw setContinue setQuit ∧ InfoLaw setStop setTraceOpcodes setCaller
theorem commandHere : CommandHere := ⟨stopLaw_proven, commandLaw_proven, continueLaw_proven, infoLaw_proven⟩
def EventHere : Prop := TraceLaw traceDispatch ∧ LineLaw dispatchLine ∧ CallLaw dispatchCall ∧ ReturnLaw dispatchReturn ∧ ExcLaw dispatchExc ∧ OpcodeLaw dispatchOpcode ∧ EvLaw disableEv restartEv
theorem eventHere : EventHere := ⟨traceLaw_proven, lineLaw_proven, callLaw_proven, returnLaw_proven, excLaw_proven, opcodeLaw_proven, evLaw_proven⟩
def StackHere : Prop := StackLaw getStack ∧ EntryLaw formatEntry
theorem stackHere : StackHere := ⟨stackLaw_proven, entryLaw_proven⟩
def FrameLeftHere : Prop := FrameLeft traceDispatch
theorem frameLeftHere_refuted : ¬FrameLeftHere := frameLeft_refuted
end PyLean.TextLibs.Bd
