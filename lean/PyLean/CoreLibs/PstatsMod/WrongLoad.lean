import PyLean.CoreLibs.PstatsMod.BrowserLaw
import PyLean.CoreLibs.PstatsMod.WrongPrint

/-! Lib/pstats.py: wrong versions of the loading functions and of the browser's commands, each refused by the law of its function. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.PstatsMod
open PyLean.Binary64

/-- A world that keeps a log: file `a` holds a function, `m` the marker and a function, `e` an empty dict, `t` an int in place of an entry, `x` cannot be read, others do not exist (`ext 1`, an OSError). -/
def LW : World (List Txt) where
  write i := fun t w => (none, w ++ [dec i ++ t])
  opens t wb w := (if t ∈ [tx "a", tx "m", tx "e", tx "t", tx "x"] then .ok (t.headD 0) else .error (.ext 1), w ++ [tx "open"])
  load f w := (if f = 97 then .ok [.entry fa (en 1 1 [])] else if f = 109 then .ok [.marker (.ext 3), .entry fa (en 1 1 [])] else if f = 101 then .ok [] else if f = 116 then .ok [.bad (.ext 3)] else .error (.ext 2), w ++ [tx "load"])
  dump f s w := (.ok (), w ++ [tx "dump"])
  close f w := (none, w ++ [tx "close"])
  stamp t w := (some (tx "now"), w ++ [tx "stamp"])
  create p w := (none, w ++ [tx "create"])
  getStats p w := (.ok [.entry fa (en 1 1 [])], w ++ [tx "get"])
  clear p w := (none, w ++ [tx "clear"])
  repr t := t
  reprObj _ := tx "obj"
  reprCls b := if b then tx "Sampled" else tx "Stats"
  isOS e := decide (e = .ext 1)
  isExc e := decide (e ≠ .ext 9)
  str e := tx "text"
  cls e := tx "Name"
  arg1 e := if e = .ext 1 then some (tx "no file") else none
  split t := if t = [] then [] else [t]
  toInt t := if t = tx "1" then some 1 else none
  toFloat t := if t = tx "2.0" then some (F64.ofInt 2) else if t = tx "1.0" then some F64.one else none

section
variable {ω : Type} (W : World ω)
/-- The marker stays among the items. -/
def wLo1 (s : Loaded) (a : Arg) (w : ω) : R Unit × (Loaded × ω) := match a with
  | .file t => match withFile W t false W.load w with
    | (.ok raw, v) => let r := loadStats W s a w; (r.1, ((r.2.1.1, raw, r.2.1.2.2), r.2.2))
    | (.error e, v) => (.error e, (s, v))
  | a => loadStats W s a w
/-- An empty dict of a file is accepted. -/
def wLo2 (s : Loaded) (a : Arg) (w : ω) : R Unit × (Loaded × ω) := match a with
  | .file t => let r := loadStats W s a w; (match r.1 with | .error (.typeError _) => .ok () | r => r, r.2)
  | a => loadStats W s a w
/-- The profile object keeps its stats. -/
def wLo3 (s : Loaded) (a : Arg) (w : ω) : R Unit × (Loaded × ω) := match a with
  | .profile p => match W.create p w with
    | (some e, w) => (.error e, (s, w))
    | (none, w) => match W.getStats p w with | (.error e, w) => (.error e, (s, w)) | (.ok r, w) => (.ok (), ((s.1, r, s.2.2), w))
  | a => loadStats W s a w
/-- The file stays open. -/
def wLo4 (s : Loaded) (a : Arg) (w : ω) : R Unit × (Loaded × ω) := loadStats { W with close := fun _ w => (none, w) } s a w
/-- Any other object is refused, even by an object that has a table. -/
def wLo5 (s : Loaded) (a : Arg) (w : ω) : R Unit × (Loaded × ω) := match a with | .other i => (.error (noStats W s.1 (W.reprObj i)), (s, w)) | a => loadStats W s a w
/-- An empty dict in a file leaves the old table. -/
def wLo6 (s : Loaded) (a : Arg) (w : ω) : R Unit × (Loaded × ω) := match loadStats W s a w with | (.error e, (_, w)) => (.error e, (s, w)) | r => r
/-- Bad data without a word on the stream -/
def wIn1 (s : Bool) (ty : Option Txt) (st : Nat) (a : Arg) (w : ω) : R Obj × ω := init { W with write := fun _ _ w => (none, w) } s ty st a w
/-- The word goes to `sys.stdout`. -/
def wIn2 (s : Bool) (ty : Option Txt) (st : Nat) (a : Arg) (w : ω) : R Obj × ω := init W s ty 0 a w
/-- The totals are not counted. -/
def wIn3 (s : Bool) (ty : Option Txt) (st : Nat) (a : Arg) (w : ω) : R Obj × ω := let r := init W s ty st a w; (r.1.map fun o => { o with totalCalls := 0 }, r.2)
/-- An entry whose name cannot be made is passed over. -/
def wIn4 (s : Bool) (ty : Option Txt) (st : Nat) (a : Arg) (w : ω) : R Obj × ω := match init W s ty st a w with
  | (.error e, v) => if e = tooLong then (.ok { sampled := s, sortType := ty }, v) else (.error e, v)
  | r => r
/-- The old `sort_type` is forgotten. -/
def wIn5 (s : Bool) (ty : Option Txt) (st : Nat) (a : Arg) (w : ω) : R Obj × ω := init W s none st a w
/-- The items from the first to the last -/
def wAd1 (o : Obj) (l : List (Option Item)) (w : ω) : R Unit × (Obj × ω) := addItems W o l.reverse w
/-- Only the last item -/
def wAd2 (o : Obj) (l : List (Option Item)) (w : ω) : R Unit × (Obj × ω) := addItems W o (l.drop (l.length - 1)) w
/-- An object of the other class is added too. -/
def wAd3 (o : Obj) (l : List (Option Item)) (w : ω) : R Unit × (Obj × ω) := addItems W o (l.map fun | some (.stats p i) => some (.stats { p with sampled := o.sampled } i) | i => i) w
/-- The object itself is added as it was before the call. -/
def wAd4 (o : Obj) (l : List (Option Item)) (w : ω) : R Unit × (Obj × ω) := addItems W o (l.map fun i => some (i.getD (.stats o 0))) w
/-- The object itself adds nothing. -/
def wAd5 (o : Obj) (l : List (Option Item)) (w : ω) : R Unit × (Obj × ω) := addItems W o (l.filter (·.isSome)) w
/-- Opened for reading -/
def wDu1 (o : Obj) (t : Txt) (w : ω) : R Unit × ω := withFile W t false (fun f => W.dump f o.stats) w
/-- Not closed -/
def wDu2 (o : Obj) (t : Txt) (w : ω) : R Unit × ω := match W.opens t true w with | (.error e, w) => (.error e, w) | (.ok f, w) => W.dump f o.stats w
/-- An empty table -/
def wDu3 (o : Obj) (t : Txt) (w : ω) : R Unit × ω := dumpStats W { o with stats := [] } t w
/-- The first argument is added too. -/
def wNe1 (l : List Item) (s : Option (Nat × Bool)) (w : ω) : R (Obj × Nat) × ω := newStats W false (l ++ l.take 1) s w
/-- A stream that is false is used. -/
def wNe2 (l : List Item) (s : Option (Nat × Bool)) (w : ω) : R (Obj × Nat) × ω := newStats W false l (s.map fun p => (p.1, true)) w
/-- The other arguments are not looked at. -/
def wNe3 (l : List Item) (s : Option (Nat × Bool)) (w : ω) : R (Obj × Nat) × ω := newStats W false (l.take 1) s w
/-- The words of Stats -/
def wSa1 (l : List Item) (s : Option (Nat × Bool)) (w : ω) : R (Obj × Nat) × ω := newStats W true l s w
def wSa2 (l : List Item) (s : Option (Nat × Bool)) (w : ω) : R (Obj × Nat) × ω := match newStats W false l s w with | (.ok (o, n), w) => (.ok ({ o with sortArg := sortSampled }, n), w) | r => r
def wSa3 (l : List Item) (s : Option (Nat × Bool)) (w : ω) : R (Obj × Nat) × ω := newSampled W l none w
/-- The marker is not looked for. -/
def wFa1 (raw : Raw) (w : ω) : R Obj × ω := finish W 0 none (false, raw, []) w
/-- A Stats object, though without the marker -/
def wFa2 (raw : Raw) (w : ω) : R Obj × ω := finish W 0 none (false, raw.filter (fun i => !i.isMarker), []) w
/-- Always a SampledStats -/
def wFa3 (raw : Raw) (w : ω) : R Obj × ω := factory W (.marker (.ext 0) :: raw) w
end
theorem load_one {f} (h : LoadLaw @f) (s a w) : f LW s a w = loadStats LW s a w := (load_eq LW (h _ LW s a w)).symm
theorem init_one {f} (h : InitLaw @f) (s ty st a w) : f LW s ty st a w = init LW s ty st a w := (init_eq LW (h _ LW s ty st a w)).symm
theorem add_one {f} (h : AddItemsLaw @f) (o l w) : f LW o l w = addItems LW o l w := (addLoop_way_eq LW (h _ LW o l w)).symm
theorem dump_one {f} (h : DumpLaw @f) (o t w) : f LW o t w = dumpStats LW o t w := (with_eq LW (h _ LW o t w)).symm
theorem new_one {f} (h : NewLaw @f) (l s w) : f LW l s w = newStats LW false l s w := (new_eq LW (h _ LW l s w)).symm
theorem sampled_one {f} (h : NewSampledLaw @f) (l s w) : f LW l s w = newSampled LW l s w := by
  obtain ⟨r, h1, h2⟩ := h _ LW l s w
  obtain ⟨r', g1, g2⟩ := sampled_law _ LW l s w
  have a := (new_eq LW h1).symm.trans (new_eq LW g1)
  obtain ⟨a1, a2⟩ := Prod.mk.inj a
  refine Prod.ext ?_ a2
  rw [h2, g2, a1]
theorem factory_one {f} (h : FactoryLaw @f) (raw w) : f LW raw w = factory LW raw w := (factory_eq LW (h _ LW raw w)).symm
theorem wLo1_no : ¬LoadLaw @wLo1 := fun h => absurd (load_one h (false, [], []) (.file (tx "m")) []) (by decide +kernel)
theorem wLo2_no : ¬LoadLaw @wLo2 := fun h => absurd (load_one h (false, [], []) (.file (tx "e")) []) (by decide +kernel)
theorem wLo3_no : ¬LoadLaw @wLo3 := fun h => absurd (load_one h (false, [], []) (.profile 0) []) (by decide +kernel)
theorem wLo4_no : ¬LoadLaw @wLo4 := fun h => absurd (load_one h (false, [], []) (.file (tx "a")) []) (by decide +kernel)
theorem wLo5_no : ¬LoadLaw @wLo5 := fun h => absurd (load_one h (false, [.entry fa (en 1 1 [])], [tx "a"]) (.other 0) []) (by decide +kernel)
theorem wLo6_no : ¬LoadLaw @wLo6 := fun h => absurd (load_one h (false, [.entry fa (en 1 1 [])], [tx "a"]) (.file (tx "e")) []) (by decide +kernel)
/-- One whose files hold a function with a line of too many digits -/
def LWh : World (List Txt) := { LW with load := fun _ w => (.ok [.entry fh (en 1 1 [])], w) }
theorem wIn4_no : ¬InitLaw @wIn4 := fun h => absurd (congrArg (·.1) (init_eq LWh (h _ LWh false none 1 (.file (tx "a")) []))) (by decide +kernel)
theorem wIn5_no : ¬InitLaw @wIn5 := fun h => absurd (init_one h false (some (tx "x")) 1 .none []) (by decide +kernel)
theorem wAd4_no : ¬AddItemsLaw @wAd4 := fun h => absurd (add_one h { totalCalls := 1 } [none, none] []) (by decide +kernel)
theorem wAd5_no : ¬AddItemsLaw @wAd5 := fun h => absurd (add_one h { totalCalls := 1 } [none] []) (by decide +kernel)
theorem wIn1_no : ¬InitLaw @wIn1 := fun h => absurd (init_one h false none 1 (.file (tx "t")) []) (by decide +kernel)
theorem wIn2_no : ¬InitLaw @wIn2 := fun h => absurd (init_one h false none 1 (.file (tx "t")) []) (by decide +kernel)
theorem wIn3_no : ¬InitLaw @wIn3 := fun h => absurd (init_one h false none 1 (.file (tx "a")) []) (by decide +kernel)
theorem wAd1_no : ¬AddItemsLaw @wAd1 := fun h => absurd (add_one h {} [some (.arg (.file (tx "a"))), some (.arg (.file (tx "b")))] []) (by decide +kernel)
theorem wAd2_no : ¬AddItemsLaw @wAd2 := fun h => absurd (add_one h {} [some (.arg (.file (tx "a"))), some (.arg (.file (tx "a")))] []) (by decide +kernel)
theorem wAd3_no : ¬AddItemsLaw @wAd3 := fun h => absurd (add_one h {} [some (.stats { sampled := true } 0)] []) (by decide +kernel)
/-- One whose `open` fails for writing -/
def LW2 : World (List Txt) := { LW with opens := fun t wb w => (if wb then .error (.ext 1) else .ok 0, w) }
theorem wDu1_no : ¬DumpLaw @wDu1 := fun h => absurd ((with_eq LW2 (h _ LW2 {} [] [])).symm.trans (with_eq LW2 (with_law LW2 [] true _ []))) (by decide +kernel)
theorem wDu2_no : ¬DumpLaw @wDu2 := fun h => absurd (dump_one h {} (tx "a") []) (by decide +kernel)
/-- One that logs what is dumped -/
def LW3 : World (List Txt) := { LW with dump := fun _ s w => (.ok (), w ++ s.keys.map stdString) }
theorem wDu3_no : ¬DumpLaw @wDu3 := fun h => absurd ((with_eq LW3 (h _ LW3 o1 (tx "a") [])).symm.trans (with_eq LW3 (with_law LW3 (tx "a") true _ []))) (by decide +kernel)
theorem wNe1_no : ¬NewLaw @wNe1 := fun h => absurd (new_one h [.arg (.file (tx "a"))] none []) (by decide +kernel)
theorem wNe2_no : ¬NewLaw @wNe2 := fun h => absurd (new_one h [] (some (3, false)) []) (by decide +kernel)
theorem wNe3_no : ¬NewLaw @wNe3 := fun h => absurd (new_one h [.arg .none, .arg (.file (tx "a"))] none []) (by decide +kernel)
theorem wSa1_no : ¬NewSampledLaw @wSa1 := fun h => absurd (sampled_one h [] none []) (by decide +kernel)
theorem wSa2_no : ¬NewSampledLaw @wSa2 := fun h => absurd (sampled_one h [] none []) (by decide +kernel)
theorem wSa3_no : ¬NewSampledLaw @wSa3 := fun h => absurd (sampled_one h [] (some (3, true)) []) (by decide +kernel)
theorem wFa1_no : ¬FactoryLaw @wFa1 := fun h => absurd (factory_one h [.marker (.ext 3)] []) (by decide +kernel)
theorem wFa2_no : ¬FactoryLaw @wFa2 := fun h => absurd (factory_one h [.marker (.ext 3)] []) (by decide +kernel)
theorem wFa3_no : ¬FactoryLaw @wFa3 := fun h => absurd (factory_one h [] []) (by decide +kernel)
def wSk1 (l : List Txt) (m : Dict Txt Member) : R Member × Dict Txt Member := ((sortKeyNew l m).1, m)
def wSk2 (l : List Txt) (m : Dict Txt Member) : R Member × Dict Txt Member := match l with | [] => sortKeyNew l m | v :: _ => ((sortKeyNew l m).1, (sortKeyNew (v :: l) m).2)
def wSk3 (l : List Txt) (m : Dict Txt Member) : R Member × Dict Txt Member := ((sortKeyNew l m).1.map fun x => { x with all := x.all.drop 1 }, (sortKeyNew l m).2)
theorem wSk1_no : ¬SortKeyLaw wSk1 := fun h => by
  obtain ⟨d, h1, _, h2⟩ := (h []).2 [1] [[2]]
  have := congrArg Prod.snd h1; dsimp only [wSk1] at this; subst this
  exact absurd (h2 [2]) (by decide)
theorem wSk2_no : ¬SortKeyLaw wSk2 := fun h => by
  obtain ⟨d, h1, h2, _⟩ := (h []).2 [1] [[2]]
  have := congrArg (fun x => x.2.keys) h1; dsimp only at this; rw [h2] at this; exact absurd this (by decide)
theorem wSk3_no : ¬SortKeyLaw wSk3 := fun h => by
  obtain ⟨d, h1, _, _⟩ := (h []).2 [1] [[2]]
  have := congrArg Prod.fst h1; dsimp only at this; revert this; decide

/-! ### The browser -/

section
variable {ω : Type} (W : World ω)
def wHp1 (n : String) : B ω := if n = "help_read" then help W "reverse" else method W n
def wHp2 (n : String) : B ω := if n = "help_stats" then genericHelp W else method W n
def wHp3 (n : String) : B ω := fun s => ((method W n s).1.map fun _ => some 0, (method W n s).2)
def wEn1 {ω : Type} (_ : World ω) (l : Txt) : B ω := fun s => (.ok (some 1), s)
def wEn2 (l : Txt) : B ω := say W [[[]]] none
def wEn3 {ω : Type} (l : Txt) : B ω := fun s => (.ok none, s)
/-- 1.0 is outside. -/
def wGe1 (X : Outside) (r : Report) (l : Txt) : B ω := generic { W with toFloat := fun t => (W.toFloat t).map fun x => if x = F64.one then F64.ofInt 2 else x } X r l
/-- A fraction outside ends the command. -/
def wGe2 (X : Outside) (r : Report) (l : Txt) : B ω := fun s => if (terms W (W.split l)).2 = [] then generic W X r l s else say W (terms W (W.split l)).2 (some 0) s
/-- Ints are patterns. -/
def wGe3 (X : Outside) (r : Report) (l : Txt) : B ω := generic { W with toInt := fun _ => none } X r l
/-- An OSError goes out. -/
def wAc1 (l : Txt) : B ω := doAdd { W with isOS := fun _ => false } l
/-- Every exception is caught. -/
def wAc2 (l : Txt) : B ω := doAdd { W with isOS := fun _ => true } l
def wAc3 (l : Txt) : B ω := fun s => match s.1.stats with | none => (.ok (some 0), s) | _ => doAdd W l s
/-- The prompt changes though the file cannot be read. -/
def wRe1 (l : Txt) : B ω := fun s => let r := doRead W l s; (r.1, ({ r.2.1 with prompt := l ++ tx "% " }, r.2.2))
/-- Without a name nothing is read again. -/
def wRe2 (l : Txt) : B ω := fun s => if l = [] then say W [[tx "No statistics object is current -- cannot reload."]] (some 0) s else doRead W l s
/-- `files` stays empty. -/
def wRe3 (l : Txt) : B ω := fun s => let r := doRead W l s; (r.1, ({ r.2.1 with stats := r.2.1.stats.map fun o => { o with files := [] } }, r.2.2))
/-- The old object is lost if the file cannot be read. -/
def wRe4 (l : Txt) : B ω := fun s => doRead W l ({ s.1 with stats := none }, s.2)
def wSt1 {ω : Type} (_ : World ω) (p : Option Txt) (w : ω) : R Browser × ω := (.ok {}, w)
def wSt2 (p : Option Txt) (w : ω) : R Browser × ω := newBrowser W (some (p.getD [])) w
def wSt3 (p : Option Txt) (w : ω) : R Browser × ω := ((newBrowser W p w).1.map fun b => { b with prompt := tx "% " }, (newBrowser W p w).2)
def wRv1 (l : Txt) : B ω := fun s => match s.1.stats with | some _ => (.ok (some 0), s) | none => doReverse W l s
def wRv2 (l : Txt) : B ω := fun s => ((doReverse W l s).1.map fun _ => none, (doReverse W l s).2)
def wRv3 (l : Txt) : B ω := fun s => match s.1.stats with | none => (.ok (some 0), s) | _ => doReverse W l s
def wSc1 (l : Txt) : B ω := fun s => ((doStrip W l s).1.map fun _ => some 0, (doStrip W l s).2)
def wSc2 (l : Txt) : B ω := fun s => match s.1.stats with | some _ => (.ok none, s) | none => doStrip W l s
def wSc3 (l : Txt) : B ω := fun s => match s.1.stats with | none => (.ok none, s) | _ => doStrip W l s
/-- Unknown words go to `sort_stats`. -/
def wSo1 (l : Txt) : B ω := fun s => match s.1.stats with
  | some o => if l = [] then doSort W l s else match sortStats sortDefault o ((W.split l).map .text) with | (o, r) => (r.map fun _ => some 0, ({ s.1 with stats := some o }, s.2))
  | none => doSort W l s
/-- Nothing is listed for an empty line. -/
def wSo2 (l : Txt) : B ω := fun s => if l = [] then (.ok (some 0), s) else doSort W l s
/-- Without an object 0 -/
def wSo3 (l : Txt) : B ω := fun s => match s.1.stats with | none => say W noObject (some 0) s | _ => doSort W l s
end
/-- All words -/
def wCo1 (t : Txt) : List Txt := sortDefault.keys
/-- The word itself is left out. -/
def wCo2 (t : Txt) : List Txt := (completeSort t).filter fun a => decide (a ≠ t)
/-- The other way round -/
def wCo3 (t : Txt) : List Txt := (completeSort t).reverse
def wPo1 {α : Type} (truth : α → Bool) (stop : α) (l : Txt) : Option α := some stop
def wPo2 {α : Type} (truth : α → Bool) (stop : α) (l : Txt) : Option α := none
def wPo3 {α : Type} (truth : α → Bool) (stop : α) (l : Txt) : Option α := if truth stop then none else some stop
abbrev s0 : Browser × List Txt := ({}, [])
abbrev s1 : Browser × List Txt := ({ stats := some o1 }, [])
theorem help_one {f} (h : HelpLaw @f) (s) (n) (hn : n ∈ helpNames) : f LW n s = method LW n s := tells_fun LW (h _ LW s n hn) (help_law _ LW s n hn)
theorem wHp1_no : ¬HelpLaw @wHp1 := fun h => absurd (help_one h s0 "help_read" (by decide)) (by decide +kernel)
theorem wHp2_no : ¬HelpLaw @wHp2 := fun h => absurd (help_one h s0 "help_stats" (by decide)) (by decide +kernel)
theorem wHp3_no : ¬HelpLaw @wHp3 := fun h => absurd (help_one h s0 "help_help" (by decide)) (by decide +kernel)
theorem wEn1_no : ¬EndLaw @wEn1 @doQuit := fun h => absurd (tells_fun LW (h _ LW [] s0).1 (end_law _ LW [] s0).1) (by decide +kernel)
theorem wEn2_no : ¬EndLaw @wEn2 @doQuit := fun h => absurd (tells_fun LW (h _ LW [] s0).1 (end_law _ LW [] s0).1) (by decide +kernel)
theorem wEn3_no : ¬EndLaw @doEOF @wEn3 := fun h => absurd (h _ LW [] s0).2 (by decide +kernel)
/-- The law of `generic` has one solution. -/
theorem generic_one {ω : Type} (W : World ω) {f} (h : GenericLaw @f) (X fn line s) : f W X fn line s = generic W X fn line s := by
  obtain ⟨a, m, h1, h2, h3⟩ := h _ W X fn line s
  obtain ⟨a', m', g1, g2, g3⟩ := generic_law _ W X fn line s
  obtain ⟨rfl, rfl⟩ := argued_fun W h1 g1
  rcases c : s.1.stats with _ | o
  · exact tells_fun W (h2 c) (g2 c)
  · obtain ⟨x, v, a1, a2, a3⟩ := h3 o c
    obtain ⟨y, u, b1, b2, b3⟩ := g3 o c
    obtain ⟨rfl, rfl⟩ := sent_fun a1 b1
    cases x with
    | some e => rw [a2 e rfl, b2 e rfl]
    | none =>
      cases fn <;> exact (a3 rfl _ _ _ rfl).trans (b3 rfl _ _ _ rfl).symm
theorem wGe1_no : ¬GenericLaw @wGe1 := fun h => absurd (generic_one LW h X0 .stats (tx "1.0") s0) (by decide +kernel)
theorem wGe2_no : ¬GenericLaw @wGe2 := fun h => absurd (generic_one LW h X0 .stats (tx "2.0") s0) (by decide +kernel)
theorem wGe3_no : ¬GenericLaw @wGe3 := fun h => absurd (generic_one LW h X0 .stats (tx "1") s1) (by decide +kernel)
theorem addCmd_one {f} (h : AddCmdLaw @f) (l s) : f LW l s = doAdd LW l s := (addCmd_eq LW (h _ LW l s)).symm
theorem wAc1_no : ¬AddCmdLaw @wAc1 := fun h => absurd (addCmd_one h (tx "none") s1) (by decide +kernel)
theorem wAc2_no : ¬AddCmdLaw @wAc2 := fun h => absurd (addCmd_one h (tx "x") s1) (by decide +kernel)
theorem wAc3_no : ¬AddCmdLaw @wAc3 := fun h => absurd (addCmd_one h (tx "a") s0) (by decide +kernel)
theorem readCmd_one {f} (h : ReadCmdLaw @f) (l s) : f LW l s = doRead LW l s := (readCmd_eq LW (h _ LW l s)).symm
theorem wRe1_no : ¬ReadCmdLaw @wRe1 := fun h => absurd (readCmd_one h (tx "none") s1) (by decide +kernel)
theorem wRe2_no : ¬ReadCmdLaw @wRe2 := fun h => absurd (readCmd_one h [] ({ prompt := tx "a% " }, [])) (by decide +kernel)
theorem wRe3_no : ¬ReadCmdLaw @wRe3 := fun h => absurd (readCmd_one h (tx "a") s0) (by decide +kernel)
theorem wRe4_no : ¬ReadCmdLaw @wRe4 := fun h => absurd (readCmd_one h (tx "x") s1) (by decide +kernel)
theorem start_one {f} (h : StartLaw @f) (p w) : f LW p w = newBrowser LW p w := (start_eq LW (h _ LW p w)).symm
theorem wSt1_no : ¬StartLaw @wSt1 := fun h => absurd (start_one h (some (tx "a")) []) (by decide +kernel)
theorem wSt2_no : ¬StartLaw @wSt2 := fun h => absurd (start_one h none []) (by decide +kernel)
theorem wSt3_no : ¬StartLaw @wSt3 := fun h => absurd (start_one h (some (tx "a")) []) (by decide +kernel)
theorem wRv1_no : ¬ReverseCmdLaw @wRv1 := fun h => absurd ((h _ LW [] s1).2 o1 rfl) (by decide +kernel)
theorem wRv2_no : ¬ReverseCmdLaw @wRv2 := fun h => absurd ((h _ LW [] s1).2 o1 rfl) (by decide +kernel)
theorem wRv3_no : ¬ReverseCmdLaw @wRv3 := fun h => absurd (tells_fun LW ((h _ LW [] s0).1 rfl) ((reverseCmd_law _ LW [] s0).1 rfl)) (by decide +kernel)
theorem wSc1_no : ¬StripCmdLaw @wSc1 := fun h => absurd (tells_fun LW ((h _ LW [] s0).1 rfl) ((stripCmd_law _ LW [] s0).1 rfl)) (by decide +kernel)
theorem wSc2_no : ¬StripCmdLaw @wSc2 := fun h => absurd ((h _ LW [] s1).2 o1 _ _ rfl rfl) (by decide +kernel)
theorem wSc3_no : ¬StripCmdLaw @wSc3 := fun h => absurd (tells_fun LW ((h _ LW [] s0).1 rfl) ((stripCmd_law _ LW [] s0).1 rfl)) (by decide +kernel)
theorem sortCmd_list {f} (h : SortCmdLaw @f) (line s) (o) (ho : s.1.stats = some o) (hv : ¬(line ≠ [] ∧ ∀ t ∈ LW.split line, t ∈ (sortArgDefs sortDefault o).sortArg.keys)) : f LW line s = doSort LW line s := by
  obtain ⟨x, v, a1, a2⟩ := ((h _ LW line s).2 o ho).2 hv
  obtain ⟨y, u, b1, b2⟩ := ((sortCmd_law _ LW line s).2 o ho).2 hv
  obtain ⟨rfl, rfl⟩ := sent_fun a1 b1
  rw [a2, b2]
theorem wSo1_no : ¬SortCmdLaw @wSo1 := fun h => absurd (sortCmd_list h (tx "x") s1 o1 rfl (by decide +kernel)) (by decide +kernel)
theorem wSo2_no : ¬SortCmdLaw @wSo2 := fun h => absurd (sortCmd_list h [] s1 o1 rfl (by decide)) (by decide +kernel)
theorem wSo3_no : ¬SortCmdLaw @wSo3 := fun h => absurd (tells_fun LW ((h _ LW [] s0).1 rfl) ((sortCmd_law _ LW [] s0).1 rfl)) (by decide +kernel)
theorem wCo1_no : ¬CompleteLaw wCo1 := fun h => by
  obtain ⟨⟨b, hb⟩, _⟩ := ((h (tx "z")).2 (tx "calls")).1 (by decide)
  have := congrArg List.head? hb; exact absurd (show some 99 = some 122 from this) (by decide)
theorem wCo2_no : ¬CompleteLaw wCo2 := fun h => absurd (((h (tx "calls")).2 (tx "calls")).2 ⟨⟨[], by simp⟩, by decide⟩) (by decide)
theorem wCo3_no : ¬CompleteLaw wCo3 := fun h => absurd (h (tx "c")).1 (by decide)
theorem wPo1_no : ¬PostLaw @wPo1 := fun h => absurd ((h Bool id false []).2 rfl) (by decide)
theorem wPo2_no : ¬PostLaw @wPo2 := fun h => absurd ((h Bool id true []).1 rfl) (by decide)
theorem wPo3_no : ¬PostLaw @wPo3 := fun h => absurd ((h Bool id true []).1 rfl) (by decide)
end PyLean.CoreLibs.PstatsMod
