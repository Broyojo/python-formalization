import PyLean.TextLibs.Fc.Spec
import PyLean.TextLibs.Tb.SuggestWrong

/-! Wrong functions that the statements of Spec.lean refute. -/

namespace PyLean.TextLibs.Fc

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Tb.Tp

def nah (n : Int) : Tp.Item := { it n with b := false }
def ten : List Tp.Item := (List.range 12).map fun (n : Nat) => nah n
def yes : List Tp.Item := (List.range 12).map fun (n : Nat) => it n
def none3 : List Tp.Item := List.replicate 12 (nah 1) ++ [{ nah 1 with o := [0] }]

theorem clear_wrong : ¬Only (ClearSteps tW) (fun _ => pure ()) := wrong clear_only tW, (), []
/-- `shallow` taken as true; the files exchanged; no cache; the outcome of the comparison without its place in the cache -/
theorem cmp_wrong : ¬Only (CmpSteps tW) (fun a => cmp tW a.1 a.2.1 none) ∧ ¬Only (CmpSteps tW) (fun a => cmp tW a.2.1 a.1 a.2.2) ∧ ¬Only (CmpSteps tW) (fun a => tW.call "_do_cmp(_, _)" [a.1, a.2.1]) ∧ ¬Only (CmpSteps tW) (fun _ => pure (tW.bool true)) :=
  ⟨wrong cmp_only tW, (ob 1, ob 2, some [1, 0]), none3, wrong cmp_only tW, (ob 1, ob 2, none), none3, wrong cmp_only tW, (ob 1, ob 2, none), none3, wrong cmp_only tW, (ob 1, ob 2, none), none3⟩
/-- The mode without S_IFMT; size and time exchanged; no time -/
theorem sig_wrong : ¬Only (SigSteps tW) (fun a => do return tW.tup [← tW.attr "st_mode" a, ← tW.attr "st_size" a, ← tW.attr "st_mtime" a]) ∧
    ¬Only (SigSteps tW) (fun a => do let m ← tW.call "stat.S_IFMT(_)" [← tW.attr "st_mode" a]; let z ← tW.attr "st_mtime" a; return tW.tup [m, z, ← tW.attr "st_size" a]) ∧
    ¬Only (SigSteps tW) (fun a => do let m ← tW.call "stat.S_IFMT(_)" [← tW.attr "st_mode" a]; return tW.tup [m, ← tW.attr "st_size" a]) :=
  ⟨wrong sig_only tW, ob 1, ten, wrong sig_only tW, ob 1, ten, wrong sig_only tW, ob 1, ten⟩
/-- The files exchanged; not closed; not read -/
theorem doCmp_wrong : ¬Only (DoCmpSteps tW 9) (fun a => doCmp tW 9 a.2 a.1) ∧ ¬Only (DoCmpSteps tW 9) (fun a => do let p ← tW.call "open(_, _)" [a.1, str (cs "rb")]; readBoth tW 9 p (← tW.call "open(_, _)" [a.2, str (cs "rb")])) ∧
    ¬Only (DoCmpSteps tW 9) (fun a => do withX tW (← tW.call "open(_, _)" [a.1, str (cs "rb")]) fun _ => do withX tW (← tW.call "open(_, _)" [a.2, str (cs "rb")]) fun _ => pure (tW.bool true)) :=
  ⟨wrong doCmp_only tW 9, (ob 1, ob 2), yes, wrong doCmp_only tW 9, (ob 1, ob 2), yes, wrong doCmp_only tW 9, (ob 1, ob 2), yes⟩
/-- `hide` and `ignore` exchanged; `shallow` dropped; the directories exchanged -/
theorem init_wrong : ¬Only (InitSteps tW) (fun a => init tW a.self a.a a.b a.hide a.ignore a.shallow) ∧ ¬Only (InitSteps tW) (fun a => init tW a.self a.a a.b a.ignore a.hide none) ∧ ¬Only (InitSteps tW) (fun a => init tW a.self a.b a.a a.ignore a.hide a.shallow) :=
  ⟨wrong init_only tW, ⟨ob 1, ob 2, ob 3, some (ob 4), none, none⟩, [], wrong init_only tW, ⟨ob 1, ob 2, ob 3, none, none, some [1, 0]⟩, [], wrong init_only tW, ⟨ob 1, ob 2, ob 3, none, none, none⟩, []⟩
/-- The right side first; not sorted; the left side alone -/
theorem phase0_wrong : ¬Only (Phase0Steps tW) (fun x => do listSide tW x "right"; listSide tW x "left") ∧ ¬Only (Phase0Steps tW) (fun x => do listSide tW x "left"; listSide tW x "right") ∧ ¬Only (Phase0Steps tW) (fun x => listSide tW x "left") :=
  ⟨wrong phase0_only tW, ob 1, ten, wrong phase0_only tW, ob 1, (ten ++ ten), wrong phase0_only tW, ob 1, ten⟩
/-- The lists not emptied; every name in `common_funny`; every name in `common_files` -/
theorem phase2_wrong : ¬Only (Phase2Steps tW 9) (fun d => do loop tW 9 (← tW.attr "common" d) (sortName tW d)) ∧
    ¬Only (Phase2Steps tW 9) (fun d => do tW.setattr "common_dirs" d (tW.lst []); tW.setattr "common_files" d (tW.lst []); tW.setattr "common_funny" d (tW.lst []); loop tW 9 (← tW.attr "common" d) (app tW d "common_funny")) ∧
    ¬Only (Phase2Steps tW 9) (fun d => do tW.setattr "common_dirs" d (tW.lst []); tW.setattr "common_files" d (tW.lst []); tW.setattr "common_funny" d (tW.lst []); loop tW 9 (← tW.attr "common" d) (app tW d "common_files")) :=
  ⟨wrong phase2_only tW 9, ob 1, [halt, halt, halt, halt, halt, halt], wrong phase2_only tW 9, ob 1, [it 1, it 1, it 1, it 1, it 1, it 1, halt, halt, halt, halt], wrong phase2_only tW 9, ob 1, [it 1, it 1, it 1, it 1, it 1, it 1, halt, halt, halt, halt]⟩
def p3 (names : List String) (l r : String) (d : V) : M St Unit := do
  let a ← tW.attr l d; let b ← tW.attr r d; let c ← tW.attr "common_files" d
  let (x, y, z) ← tW.triple (← tW.call "cmpfiles(_, _, _, _)" [a, b, c, ← tW.attr "shallow" d])
  tW.setattr (names.getD 0 "") d x; tW.setattr (names.getD 1 "") d y; tW.setattr (names.getD 2 "") d z
def tri : List Tp.Item := [it 1, it 2, it 3, it 4, { it 1 with o := seq 5 [ob 5, ob 6, ob 7] }]
/-- Equal and different files exchanged; the last two exchanged; the directories exchanged -/
theorem phase3_wrong : ¬Only (Phase3Steps tW) (p3 ["diff_files", "same_files", "funny_files"] "left" "right") ∧ ¬Only (Phase3Steps tW) (p3 ["same_files", "funny_files", "diff_files"] "left" "right") ∧
    ¬Only (Phase3Steps tW) (p3 ["same_files", "diff_files", "funny_files"] "right" "left") :=
  ⟨wrong phase3_only tW, ob 1, tri, wrong phase3_only tW, ob 1, tri, wrong phase3_only tW, ob 1, tri⟩
def p4 (reset : Bool) (i h : String) (d : V) : M St Unit := do
  if reset then tW.setattr "subdirs" d (← tW.call "{}" [])
  loop tW 9 (← tW.attr "common_dirs" d) fun x => do
    let a ← joined tW d "left" x; let b ← joined tW d "right" x
    let i ← tW.attr i d; let h ← tW.attr h d
    let v ← tW.call "_.__class__(_, _, _, _, shallow=_)" [d, a, b, i, h, ← tW.attr "shallow" d]
    let _ ← tW.call "_[_] = _" [← tW.attr "subdirs" d, x, v]
def turn : List Tp.Item := it 1 :: it 2 :: it 3 :: it 4 :: yes ++ [halt]
/-- `subdirs` not made anew; `ignore` and `hide` exchanged; an empty dict -/
theorem phase4_wrong : ¬Only (Phase4Steps tW 9) (p4 false "ignore" "hide") ∧ ¬Only (Phase4Steps tW 9) (p4 true "hide" "ignore") ∧ ¬Only (Phase4Steps tW 9) (fun d => do tW.setattr "subdirs" d (← tW.call "{}" [])) :=
  ⟨wrong phase4_only tW 9, ob 1, [halt, halt, halt, halt], wrong phase4_only tW 9, ob 1, turn, wrong phase4_only tW 9, ob 1, [halt, halt, halt, halt]⟩
/-- `phase4` of the object alone; no `phase4` of the object; `phase4` of the parts, which is one level only -/
theorem closure_wrong : ¬Only (ClosureSteps tW 9) (fun d => do let _ ← tW.call "_.phase4()" [d]) ∧ ¬Only (ClosureSteps tW 9) (fun d => subs tW 9 d fun x => do let _ ← tW.call "_.phase4_closure()" [x]) ∧
    ¬Only (ClosureSteps tW 9) (fun d => do let _ ← tW.call "_.phase4()" [d]; subs tW 9 d fun x => do let _ ← tW.call "_.phase4()" [x]) :=
  ⟨wrong closure_only tW 9, ob 1, [it 1, it 1, it 1, it 1, halt], wrong closure_only tW 9, ob 1, [it 1, it 1, it 1, it 1, halt], wrong closure_only tW 9, ob 1, [it 1, it 1, it 1, it 1, it 1, it 1, halt]⟩
/-- The first line alone; without the last list; the lists in the other order -/
theorem report_wrong : ¬Only (ReportSteps tW) (fun d => do let l ← tW.attr "left" d; let _ ← tW.call "print(_, _, _)" [str (cs "diff"), l, ← tW.attr "right" d]) ∧
    ¬Only (ReportSteps tW) (fun d => do let l ← tW.attr "left" d; let _ ← tW.call "print(_, _, _)" [str (cs "diff"), l, ← tW.attr "right" d]; eachX (fun _ p => section_ tW d p) (sections.take 6) ()) ∧
    ¬Only (ReportSteps tW) (fun d => do let l ← tW.attr "left" d; let _ ← tW.call "print(_, _, _)" [str (cs "diff"), l, ← tW.attr "right" d]; eachX (fun _ p => section_ tW d p) sections.reverse ()) :=
  ⟨wrong report_only tW, ob 1, (ten ++ ten), wrong report_only tW, ob 1, (ten ++ ten), wrong report_only tW, ob 1, (ten ++ ten)⟩
def parts : List Tp.Item := [it 1, it 1, it 1, it 1, it 1, it 1, halt]
/-- No reports of the parts; no empty line; the other method for the parts -/
theorem parts_wrong (m : String) (h : m = "_.report()" ∨ m = "_.report_full_closure()") : ¬Only (PartsSteps tW 9 m) (fun d => do let _ ← tW.call "_.report()" [d]) ∧
    ¬Only (PartsSteps tW 9 m) (fun d => do let _ ← tW.call "_.report()" [d]; subs tW 9 d fun x => do let _ ← tW.call m [x]) ∧
    ¬Only (PartsSteps tW 9 m) (reportSubs tW 9 (if m = "_.report()" then "_.report_full_closure()" else "_.report()")) := by
  rcases h with rfl | rfl
  · exact ⟨wrong parts_only tW 9 "_.report()", ob 1, parts, wrong parts_only tW 9 "_.report()", ob 1, parts, wrong parts_only tW 9 "_.report()", ob 1, parts⟩
  · exact ⟨wrong parts_only tW 9 "_.report_full_closure()", ob 1, parts, wrong parts_only tW 9 "_.report_full_closure()", ob 1, parts, wrong parts_only tW 9 "_.report_full_closure()", ob 1, parts⟩
/-- No phase; AttributeError for every name; `phase4` for every name -/
theorem get_wrong : ¬Only (GetSteps tW) (fun a => tW.attr a.2 a.1) ∧ ¬Only (GetSteps tW) (fun a => raise (.named "AttributeError" a.2)) ∧ ¬Only (GetSteps tW) (fun a => do let _ ← tW.call "dircmp.phase4(_)" [a.1]; tW.attr a.2 a.1) :=
  ⟨wrong get_only tW, (ob 1, "common"), ten, wrong get_only tW, (ob 1, "common"), ten, wrong get_only tW, (ob 1, "common"), ten⟩
def seven : List Tp.Item := [it 1, it 2, it 3, it 4, it 5, halt]
/-- The directories exchanged; `shallow` dropped; no names -/
theorem cmpfiles_wrong : ¬Only (CmpfilesSteps tW 9) (fun a => cmpfiles tW 9 a.2.1 a.1 a.2.2.1 a.2.2.2) ∧ ¬Only (CmpfilesSteps tW 9) (fun a => cmpfiles tW 9 a.1 a.2.1 a.2.2.1 none) ∧
    ¬Only (CmpfilesSteps tW 9) (fun _ => pure (tW.tup [tW.lst [], tW.lst [], tW.lst []])) :=
  ⟨wrong cmpfiles_only tW 9, (ob 1, ob 2, ob 3, none), seven, wrong cmpfiles_only tW 9, (ob 1, ob 2, ob 3, some [1, 0]), seven, wrong cmpfiles_only tW 9, (ob 1, ob 2, ob 3, none), seven⟩
def os : Tp.Item := { raise := some (.named "OSError" "x") }
def ty : Tp.Item := { raise := some (.typeError "x") }
/-- OSError goes out; 2 for every exception; not negated -/
theorem cmp__wrong : ¬Only (Cmp_Steps tW) (fun a => do let t ← tW.truth (← tW.call "abs(_)" [← tW.call "cmp(_, _, _)" [a.1, a.2.1, a.2.2]]); return tW.bool !t) ∧
    ¬Only (Cmp_Steps tW) (fun a => tryX (cmp_ tW a.1 a.2.1 a.2.2) fun _ => some (pure (tW.int 2))) ∧ ¬Only (Cmp_Steps tW) (fun a => do let t ← tW.truth (← tW.call "abs(_)" [← tW.call "cmp(_, _, _)" [a.1, a.2.1, a.2.2]]); return tW.bool t) :=
  ⟨wrong cmp__only tW, (ob 1, ob 2, ob 3), [os], wrong cmp__only tW, (ob 1, ob 2, ob 3), [ty], wrong cmp__only tW, (ob 1, ob 2, ob 3), [it 1, it 1, it 1]⟩
/-- Everything is kept; nothing; what is in `skip` -/
theorem filter_wrong : ¬Only (FilterSteps tW 9) (fun a => do let it ← tW.call "iter(_)" [a.1]; return tW.lst (← forX tW (fun r x => do let _ ← tW.test "_ in _" [x, a.2]; return r ++ [x]) it 9 [])) ∧
    ¬Only (FilterSteps tW 9) (fun _ => pure (tW.lst [])) ∧
    ¬Only (FilterSteps tW 9) (fun a => do let it ← tW.call "iter(_)" [a.1]; return tW.lst (← forX tW (fun r x => do let t ← tW.test "_ in _" [x, a.2]; return if t = true then r ++ [x] else r) it 9 [])) :=
  ⟨wrong filter_only tW 9, (ob 1, ob 2), [it 1, it 1, it 1, halt], wrong filter_only tW 9, (ob 1, ob 2), [it 1, it 1, it 1, halt], wrong filter_only tW 9, (ob 1, ob 2), [it 1, it 1, it 1, halt]⟩
def opt : List Tp.Item := [it 1, { it 1 with o := seq 5 [ob 5, ob 6] }, { it 1 with i := 2 }, it 3, it 4, it 5, it 6, it 7]
def few : List Tp.Item := [it 1, { it 1 with o := seq 5 [ob 5, ob 6] }, { it 1 with i := 1 }]
/-- No look at the number of arguments; always the short report; nothing is done -/
theorem demo_wrong : ¬Only (DemoSteps tW) (fun _ => do let (_, args) ← tW.pair (← tW.call "getopt.getopt(_, _)" [← tW.call "sys.argv[1:]" [], str (cs "r")]); let _ ← tW.num "len(_)" [args]) ∧
    ¬Only (DemoSteps tW) (fun _ => do
      let (_, args) ← tW.pair (← tW.call "getopt.getopt(_, _)" [← tW.call "sys.argv[1:]" [], str (cs "r")])
      let _ ← tW.num "len(_)" [args]
      let a ← tW.call "_[_]" [args, tW.int 0]
      let d ← tW.call "dircmp(_, _)" [a, ← tW.call "_[_]" [args, tW.int 1]]
      let _ ← tW.call "_.report()" [d]) ∧ ¬Only (DemoSteps tW) (fun _ => pure ()) :=
  ⟨wrong demo_only tW, (), few, wrong demo_only tW, (), opt, wrong demo_only tW, (), opt⟩
/-- `[4, n]` for a name, with the key `[4, k]`: the reads of a list with the names `l` -/
def two (l : List (Int × Int)) : List Tp.Item := [it 1, it 2, it 1, it 3] ++ l.flatMap (fun p => [{ it p.1 with stop := false }, it p.2, { it p.1 with stop := false }]) ++ [halt]
def sides : List Tp.Item := two [(20, 5), (21, 6), (22, 5)] ++ two [(30, 5), (31, 7)]
def p1 (names : List String) (f : List (V × V) → List (V × V) → List V × List V × List V) (d : V) : M St Unit := do
  let l ← pairs tW 9 d "left_list"
  let r ← pairs tW 9 d "right_list"
  let t := f l r
  eachX (fun _ (p : String × List V) => tW.setattr p.1 d (tW.lst p.2)) (names.zip [t.1, t.2.1, t.2.2]) ()
def sp (l r : List (V × V)) : List V × List V × List V := let t := split1 (·.1) l r; (t.1.map (·.2), t.2.1.map (·.2), t.2.2.map (·.2))
def all1 : List String := ["common", "left_only", "right_only"]
/-- Nothing stored; stored in another order; `left_only` and `right_only` exchanged; the common names in the spelling of the right side; the names compared as they are; a name for each
item, and not for each key; the left list read only once -/
theorem phase1_wrong : ¬Only (Phase1Steps tW 9) (p1 [] sp) ∧ ¬Only (Phase1Steps tW 9) (p1 all1.reverse fun l r => ((sp l r).2.2, (sp l r).2.1, (sp l r).1)) ∧
    ¬Only (Phase1Steps tW 9) (p1 ["common", "right_only", "left_only"] sp) ∧ ¬Only (Phase1Steps tW 9) (p1 all1 fun l r => ((sp r l).1, (sp l r).2)) ∧
    ¬Only (Phase1Steps tW 9) (p1 all1 fun l r => sp (l.map fun p => (p.2, p.2)) (r.map fun p => (p.2, p.2))) ∧
    ¬Only (Phase1Steps tW 9) (p1 all1 fun l r => ((l.filter fun p => r.any (·.1 == p.1)).map (·.2), (sp l r).2)) ∧
    ¬Only (Phase1Steps tW 9) (fun d => do let _ ← tW.attr "left_list" d; phase1 tW 9 d) :=
  ⟨wrong phase1_only tW 9, ob 1, sides, wrong phase1_only tW 9, ob 1, sides, wrong phase1_only tW 9, ob 1, sides, wrong phase1_only tW 9, ob 1, sides, wrong phase1_only tW 9, ob 1, sides,
    wrong phase1_only tW 9, ob 1, sides, wrong phase1_only tW 9, ob 1, sides⟩
end PyLean.TextLibs.Fc
