import PyLean.CoreLibs.Mdf.Proofs

/-! Functions that the laws of Mdf refuse, each with one change: one call in the world W0 shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Mdf.Wrong
open PyLean.CoreLibs.Flp (Exc T cs)

/-- Calls of the outside: 1 a C function, 2 repr(), 3 an exception told, 4 the name, 5 the file name, 6 a new function, 7 a store, 8 a warning -/
abbrev L := List (Nat × Nat × T)
abbrev R := St Nat L
def note (a b : Nat) (t : T) (s : R) : R := { s with out := s.out ++ [(a, b, t)] }
/-- The objects are numbers: 0 None, 1 to 6 keys, 10 to 13 C functions (0; -1 with an exception; -1 without one; 0 with one), 20 no module, 50 to 52 definitions, 100 to 103 modules. repr() of 103 and a store into it raise. -/
def W0 : World Nat L where
  none := 0
  isModule o := decide (100 ≤ o)
  isStr o := decide (1 ≤ o ∧ o ≤ 6)
  text o := cs (["", "x", "_a", "__b", "__builtins__", "y", "_"].getD o "")
  typeName _ := cs "t"
  methods d := if d = 51 then some 1 else none
  slots d := if d = 50 then none else if d = 51 then some [.exec 10, .other, .exec 11, .exec 10] else some [.exec 10, .invalid (.out 9), .exec 10]
  repr m s := if m = 103 then (.error (.out 6), note 2 m [] s) else (.ok (cs "r"), note 2 m [] s)
  call f m s := (if f = 10 then (0, none) else if f = 11 then (-1, some (.out 7)) else if f = 12 then (-1, none) else (0, some (.out 7)), note 1 (f * 1000 + m) [] s)
  unraisable _ t s := note 3 0 t s
  nameObject m s := if m = 102 then (.error (.out 5), note 4 m [] s) else (.ok 30, note 4 m [] s)
  filenameObject m s := if m = 101 then (.ok 0, note 5 m [] s) else (.ok 40, note 5 m [] s)
  newFunction d m n s := (.ok (60 + d.entry), note 6 (m * 1000 + n) d.name s)
  setAttr m t f s := if m = 103 then (.error (.out 4), note 7 f t s) else (.ok (), note 7 f t s)
  warn t s := if t.length % 2 = 1 then (.error (.out 3), note 8 0 t s) else (.ok (), note 8 0 t s)
  utf8 _ := .ok [65, 66, 0, 67]
def s0 : R where
  mods m := match m with
    | 100 => ⟨some [(1, 30)], none, 2, some 10, some 10, false, some 51, none⟩
    | 101 => ⟨some [(1, 30)], some [7], 1, some 11, none, true, some 51, some (cs "m")⟩
    | 102 => ⟨some [], none, -1, none, none, true, some 50, none⟩
    | 103 => ⟨none, none, 0, some 11, none, false, none, none⟩
    | _ => ⟨none, some [1], 5, none, some 10, false, some 51, none⟩
  out := []
structure Seen where
  mods : List (Mod Nat)
  out : L
  deriving DecidableEq
def st (s : R) : Seen := ⟨[100, 101, 102, 103, 20].map s.mods, s.out⟩
deriving instance DecidableEq for Except
def obs {α : Type} (y : α × R) : α × Seen := (y.1, st y.2)
theorem differ {α : Type} {a b : α × R} (h : a = b) (n : obs a ≠ obs b) : False := n (congrArg obs h)
theorem differs {α : Type} {a b : α} (h : a = b) (n : a ≠ b) : False := n h

/-! ### _PyModule_IsExtension(): any object; only md_exec; each definition; only a definition -/
theorem isExtension_wrong1 : ¬Law { fns with isExtension := fun W m s => (s.mods m).exec.isSome || isExtension_ W m s } := fun q => differs (isExtension_det q W0 20 s0) (by decide +kernel)
theorem isExtension_wrong2 : ¬Law { fns with isExtension := fun W m s => W.isModule m && (s.mods m).exec.isSome } := fun q => differs (isExtension_det q W0 101 s0) (by decide +kernel)
theorem isExtension_wrong3 : ¬Law { fns with isExtension := fun W m s => W.isModule m && ((s.mods m).exec.isSome || (s.mods m).tokenIsDef) } := fun q => differs (isExtension_det q W0 102 s0) (by decide +kernel)
theorem isExtension_wrong4 : ¬Law { fns with isExtension := fun W m s => W.isModule m && (match (s.mods m).token with | none => false | some d => (W.methods d).isSome) } := fun q => differs (isExtension_det q W0 100 (s0.on 100 fun r => { r with exec := none })) (by decide +kernel)

/-! ### PyModule_GetStateSize(): 0 for a wrong type; another text; a negative size as 0 -/
theorem getStateSize_wrong1 : ¬Law { fns with getStateSize := fun W m s => if W.isModule m then ((s.mods m).size, none) else (0, some (expected W m)) } := fun q => differs (q.getStateSize W0 20 s0) (by decide +kernel)
theorem getStateSize_wrong2 : ¬Law { fns with getStateSize := fun W m s => if W.isModule m then ((s.mods m).size, none) else (-1, some badArg) } := fun q => differs (q.getStateSize W0 20 s0) (by decide +kernel)
theorem getStateSize_wrong3 : ¬Law { fns with getStateSize := fun W m s => if W.isModule m then (max 0 (s.mods m).size, none) else (-1, some (expected W m)) } := fun q => differs (q.getStateSize W0 102 s0) (by decide +kernel)

/-! ### PyModule_GetToken_DuringGC(), PyModule_GetToken(): an exception where none is, or none where one is; only the token that is a definition; 0 for a wrong type -/
theorem getTokenGC_wrong1 : ¬Law { fns with getTokenGC := fun W m s => getToken_ W m s } := fun q => differs (q.getTokenGC W0 20 s0) (by decide +kernel)
theorem getTokenGC_wrong2 : ¬Law { fns with getTokenGC := fun W m s => if W.isModule m then (defOf_ m s, 0, none) else (none, -1, none) } := fun q => differs (q.getTokenGC W0 100 s0) (by decide +kernel)
theorem getTokenGC_wrong3 : ¬Law { fns with getTokenGC := fun W m s => if W.isModule m then ((s.mods m).token, 0, none) else (none, 0, none) } := fun q => differs (q.getTokenGC W0 20 s0) (by decide +kernel)
theorem getToken_wrong1 : ¬Law { fns with getToken := fun W m s => getTokenGC_ W m s } := fun q => differs (q.getToken W0 20 s0) (by decide +kernel)
theorem getToken_wrong2 : ¬Law { fns with getToken := fun W m s => if W.isModule m then (defOf_ m s, 0, none) else (none, -1, some (expected W m)) } := fun q => differs (q.getToken W0 100 s0) (by decide +kernel)
theorem getToken_wrong3 : ¬Law { fns with getToken := fun W m s => if W.isModule m then ((s.mods m).token, 0, none) else (none, -1, some badArg) } := fun q => differs (q.getToken W0 20 s0) (by decide +kernel)

/-! ### PyModule_GetDef(): each token; the text of GetToken(); no exception -/
theorem getDef_wrong1 : ¬Law { fns with getDef := fun W m s => if W.isModule m then ((s.mods m).token, none) else (none, some badArg) } := fun q => differs (q.getDef W0 100 s0) (by decide +kernel)
theorem getDef_wrong2 : ¬Law { fns with getDef := fun W m s => if W.isModule m then (defOf_ m s, none) else (none, some (expected W m)) } := fun q => differs (q.getDef W0 20 s0) (by decide +kernel)
theorem getDef_wrong3 : ¬Law { fns with getDef := fun W m s => if W.isModule m then (defOf_ m s, none) else (none, none) } := fun q => differs (q.getDef W0 20 s0) (by decide +kernel)

/-! ### PyModule_GetState_DuringGC(), PyModule_GetState(): the state of any object; an empty one for NULL; NULL always; no exception; another text -/
theorem getStateGC_wrong1 : ¬Law { fns with getStateGC := fun _ m s => (s.mods m).state } := fun q => differs (q.getStateGC W0 20 s0) (by decide +kernel)
theorem getStateGC_wrong2 : ¬Law { fns with getStateGC := fun W m s => if W.isModule m then some ((s.mods m).state.getD []) else none } := fun q => differs (q.getStateGC W0 100 s0) (by decide +kernel)
theorem getStateGC_wrong3 : ¬Law { fns with getStateGC := fun _ _ _ => none } := fun q => differs (q.getStateGC W0 101 s0) (by decide +kernel)
theorem getState_wrong1 : ¬Law { fns with getState := fun W m s => (getStateGC_ W m s, none) } := fun q => differs (q.getState W0 20 s0) (by decide +kernel)
theorem getState_wrong2 : ¬Law { fns with getState := fun W m s => if W.isModule m then (some ((s.mods m).state.getD []), none) else (none, some badArg) } := fun q => differs (q.getState W0 100 s0) (by decide +kernel)
theorem getState_wrong3 : ¬Law { fns with getState := fun W m s => if W.isModule m then ((s.mods m).state, none) else (none, some (expected W m)) } := fun q => differs (q.getState W0 20 s0) (by decide +kernel)

/-! ### run_exec_func(): the exception alone counts; the number alone counts; the cause is lost; the same text for both; an exception of repr() is lost -/
theorem runExec_wrong1 : ¬Law { fns with runExec := fun W m f s => match W.call f m s with | ((_, some e), s) => (.error (.plain e), s) | ((_, none), s) => (.ok (), s) } := fun q => differ (runExec_det q W0 100 s0 12) (by decide +kernel)
theorem runExec_wrong2 : ¬Law { fns with runExec := fun W m f s => match W.call f m s with | ((0, _), s) => (.ok (), s) | _ => runExec_ W m f s } := fun q => differ (runExec_det q W0 100 s0 13) (by decide +kernel)
theorem runExec_wrong3 : ¬Law { fns with runExec := fun W m f s => match runExec_ W m f s with | (.error (.caused e _), s) => (.error (.plain e), s) | y => y } := fun q => differ (runExec_det q W0 100 s0 13) (by decide +kernel)
theorem runExec_wrong4 : ¬Law { fns with runExec := fun W m f s => match runExec_ W m f s with | (.error (.caused _ e), s) => (.error (.caused (.msg "SystemError" (cs "execution of r failed without setting an exception")) e), s) | y => y } := fun q => differ (runExec_det q W0 100 s0 13) (by decide +kernel)
theorem runExec_wrong5 : ¬Law { fns with runExec := fun W m f s => runExec_ { W with repr := fun m s => match W.repr m s with | (.error _, s) => (.ok (cs "?"), s) | y => y } m f s } := fun q => differ (runExec_det q W0 103 s0 12) (by decide +kernel)

/-! ### alloc_state(): a state that is there is made anew; none for the size 0; one also for a negative size; no check of the type; the bytes are not zero -/
theorem allocState_wrong1 : ¬Law { fns with allocState := fun W m s => if W.isModule m then (.ok (), s.on m fun r => { r with state := some (List.replicate r.size.toNat 0) }) else allocState_ W m s } := fun q => differ (q.allocState W0 101 s0) (by decide +kernel)
theorem allocState_wrong2 : ¬Law { fns with allocState := fun W m s => if (s.mods m).size = 0 then (.ok (), s) else allocState_ W m s } := fun q => differ (q.allocState W0 103 s0) (by decide +kernel)
theorem allocState_wrong3 : ¬Law { fns with allocState := fun W m s => if W.isModule m ∧ (s.mods m).size < 0 then (.ok (), s.on m fun r => { r with state := some [] }) else allocState_ W m s } := fun q => differ (q.allocState W0 102 s0) (by decide +kernel)
theorem allocState_wrong4 : ¬Law { fns with allocState := fun W m s => if W.isModule m then allocState_ W m s else (.ok (), s) } := fun q => differ (q.allocState W0 20 s0) (by decide +kernel)
theorem allocState_wrong5 : ¬Law { fns with allocState := fun W m s => match allocState_ W m s with | (.ok (), s') => (.ok (), s'.on m fun r => { r with state := r.state.map (·.map fun b => if (s.mods m).state = none then 1 else b) }) | y => y } := fun q => differ (q.allocState W0 100 s0) (by decide +kernel)

/-! ### PyModule_ExecDef(): the first function alone; all in spite of a failure; the state is not made; an invalid slot is passed over -/
theorem execDef_wrong1 : ¬Law { fns with execDef := fun W m d s => match allocState_ W m s, W.slots d with | (.ok (), s), some (.exec f :: _) => runExec_ W m f s | _, _ => execDef_ W m d s } := fun q => differ (execDef_det q W0 101 s0 51) (by decide +kernel)
theorem execDef_wrong2 : ¬Law { fns with execDef := fun W m d s => match allocState_ W m s with | (.ok (), s) => (.ok (), ((W.slots d).getD []).foldl (fun s x => match x with | .exec f => (runExec_ W m f s).2 | _ => s) s) | y => y } := fun q => differ (execDef_det q W0 101 s0 51) (by decide +kernel)
theorem execDef_wrong3 : ¬Law { fns with execDef := fun W m d s => match W.slots d with | none => (.ok (), s) | some l => execLoop_ W m l s } := fun q => differ (execDef_det q W0 100 s0 50) (by decide +kernel)
theorem execDef_wrong4 : ¬Law { fns with execDef := fun W m d s => execDef_ { W with slots := fun d => (W.slots d).map (·.filter fun x => match x with | .invalid _ => false | _ => true) } m d s } := fun q => differ (execDef_det q W0 101 s0 52) (by decide +kernel)

/-! ### PyModule_Exec(): the definition first; md_exec alone; the state is not made without a function; a token that is no definition is taken for one -/
theorem exec_wrong1 : ¬Law { fns with exec := fun W m s => match (s.mods m).token with | some d => execDef_ W m d s | none => exec_ W m s } := fun q => differ (exec_det q W0 100 s0) (by decide +kernel)
theorem exec_wrong2 : ¬Law { fns with exec := fun W m s => match (s.mods m).exec with | some _ => exec_ W m s | none => allocState_ W m s } := fun q => differ (exec_det q W0 101 s0) (by decide +kernel)
theorem exec_wrong3 : ¬Law { fns with exec := fun W m s => match (s.mods m).exec, defOf_ m s with | none, none => (.ok (), s) | _, _ => exec_ W m s } := fun q => differ (exec_det q W0 103 s0) (by decide +kernel)

/-! ### check_api_version(): the number 3 is a mismatch; a failure for a warning; the name in full; the warning as an error is lost -/
theorem checkApi_wrong1 : ¬Law { fns with checkApi := fun W n v s => if v = 3 then checkApi_ W n 4 s else checkApi_ W n v s } := fun q => differ (checkApi_det q W0 s0 (cs "m") 3) (by decide +kernel)
theorem checkApi_wrong2 : ¬Law { fns with checkApi := fun W n v s => if v = 1013 ∨ v = 3 then (.ok (), s) else raise "SystemError" (cs "version") s } := fun q => differ (checkApi_det q W0 s0 (cs "m") 4) (by decide +kernel)
theorem checkApi_wrong3 : ¬Law { fns with checkApi := fun W n v s => if v = 1013 ∨ v = 3 then (.ok (), s) else checkApi_ W (n.take 1) v s } := fun q => differ (checkApi_det q W0 s0 (cs "mm") 4) (by decide +kernel)
theorem checkApi_wrong4 : ¬Law { fns with checkApi := fun W n v s => match checkApi_ W n v s with | (.error _, s) => (.ok (), s) | y => y } := fun q => differ (checkApi_det q W0 s0 (cs "m") 5) (by decide +kernel)

/-! ### _add_methods_to_object(): METH_STATIC alone is refused; the check of all entries comes first; the exception of a store is lost; the last entry first; the module for its name -/
theorem addMethods_wrong1 : ¬Law { fns with addMethods := fun W m n l s => addMethods_ W m n (l.map fun d => { d with flags := if d.flags = 0x11 then 1 else d.flags }) s } := fun q => differ (addMethods_det q W0 100 s0 30 [⟨cs "a", 17, 1⟩, ⟨cs "b", 1, 2⟩]) (by decide +kernel)
theorem addMethods_wrong2 : ¬Law { fns with addMethods := fun W m n l s => if l.any (fun d => d.flags &&& 0x30 ≠ 0) then raise "ValueError" (cs "module functions cannot set METH_CLASS or METH_STATIC") s else addMethods_ W m n l s } := fun q => differ (addMethods_det q W0 100 s0 30 [⟨cs "a", 1, 1⟩, ⟨cs "b", 33, 2⟩]) (by decide +kernel)
theorem addMethods_wrong3 : ¬Law { fns with addMethods := fun W m n l s => addMethods_ { W with setAttr := fun m t f s => (.ok (), (W.setAttr m t f s).2) } m n l s } := fun q => differ (addMethods_det q W0 103 s0 30 [⟨cs "a", 1, 1⟩, ⟨cs "b", 1, 2⟩]) (by decide +kernel)
theorem addMethods_wrong4 : ¬Law { fns with addMethods := fun W m n l s => addMethods_ W m n l.reverse s } := fun q => differ (addMethods_det q W0 100 s0 30 [⟨cs "a", 1, 1⟩, ⟨cs "b", 1, 2⟩]) (by decide +kernel)
theorem addMethods_wrong5 : ¬Law { fns with addMethods := fun W m _ l s => addMethods_ W m m l s } := fun q => differ (addMethods_det q W0 100 s0 30 [⟨cs "a", 1, 1⟩, ⟨cs "b", 1, 2⟩]) (by decide +kernel)

/-! ### PyModule_AddFunctions(): the module for its name; the missing name is passed; nothing is looked up for an empty table -/
theorem addFunctions_wrong1 : ¬Law { fns with addFunctions := fun W m l s => addMethods_ W m m l s } := fun q => differ (addFunctions_det q W0 100 s0 [⟨cs "a", 1, 1⟩, ⟨cs "b", 1, 2⟩]) (by decide +kernel)
theorem addFunctions_wrong2 : ¬Law { fns with addFunctions := fun W m l s => match W.nameObject m s with | (.error _, s) => addMethods_ W m W.none l s | (.ok n, s) => addMethods_ W m n l s } := fun q => differ (addFunctions_det q W0 102 s0 [⟨cs "a", 1, 1⟩, ⟨cs "b", 1, 2⟩]) (by decide +kernel)
theorem addFunctions_wrong3 : ¬Law { fns with addFunctions := fun W m l s => if l.isEmpty then (.ok (), s) else addFunctions_ W m l s } := fun q => differ (addFunctions_det q W0 102 s0 []) (by decide +kernel)

/-! ### _PyModule_GetFilenameUTF8(): a name of just maxlen bytes is too long; -1 for a missing one; all bytes also behind a NUL; the size up to the NUL -/
theorem filename_wrong1 : ¬Law { fns with filename := fun W m n s => filename_ W m (n - 1) s } := fun q => differ (q.filename W0 100 4 s0) (by decide +kernel)
theorem filename_wrong2 : ¬Law { fns with filename := fun W m n s => match filename_ W m n s with | (.ok (0, b), s) => (.ok (-1, b), s) | y => y } := fun q => differ (q.filename W0 101 4 s0) (by decide +kernel)
theorem filename_wrong3 : ¬Law { fns with filename := fun W m n s => match filename_ W m n s with | (.ok (k, _), s) => (.ok (k, [65, 66, 0, 67, 0]), s) | y => y } := fun q => differ (q.filename W0 100 4 s0) (by decide +kernel)
theorem filename_wrong4 : ¬Law { fns with filename := fun W m n s => match filename_ W m n s with | (.ok (_, b), s) => (.ok (b.length - 1, b), s) | y => y } := fun q => differ (q.filename W0 100 4 s0) (by decide +kernel)

/-! ### _PyModule_ClearDict(): one round; __builtins__ is cleared too; the names with two underscores in the first round; the names are removed; other keys are cleared too; None is counted; the text is written for verbose 1 -/
theorem clearDict_wrong1 : ¬Law { fns with clearDict := fun W v d => let r := clearLoop_ W v "#   clear[2] " (fun k => decide (W.text k ≠ cs "__builtins__")) d; r } := fun q => differs (q.clearDict W0 2 [(1, 30), (2, 31), (3, 32), (4, 33), (5, 0), (20, 34), (6, 35)]) (by decide +kernel)
theorem clearDict_wrong2 : ¬Law { fns with clearDict := fun W v d => let r := clearDict_ W v d; (r.1.map fun p => (p.1, W.none), r.2) } := fun q => differs (q.clearDict W0 0 [(1, 30), (2, 31), (3, 32), (4, 33), (5, 0), (20, 34), (6, 35)]) (by decide +kernel)
theorem clearDict_wrong3 : ¬Law { fns with clearDict := fun W v d => let a := clearLoop_ W v "#   clear[1] " (fun k => decide (char_ W k 0 = '_' ∧ W.text k ≠ cs "__builtins__")) d; let b := clearLoop_ W v "#   clear[2] " (fun k => decide (W.text k ≠ cs "__builtins__")) a.1; (b.1, a.2.1 ++ b.2.1, a.2.2 ++ b.2.2) } := fun q => differs (q.clearDict W0 0 [(1, 30), (2, 31), (3, 32), (4, 33), (5, 0), (20, 34), (6, 35)]) (by decide +kernel)
theorem clearDict_wrong4 : ¬Law { fns with clearDict := fun W v d => let r := clearDict_ W v d; (r.1.filter fun p => decide (p.2 ≠ W.none), r.2) } := fun q => differs (q.clearDict W0 0 [(1, 30), (2, 31), (3, 32), (4, 33), (5, 0), (20, 34), (6, 35)]) (by decide +kernel)
theorem clearDict_wrong5 : ¬Law { fns with clearDict := fun W v d => clearDict_ { W with isStr := fun _ => true } v d } := fun q => differs (q.clearDict W0 0 [(1, 30), (2, 31), (3, 32), (4, 33), (5, 0), (20, 34), (6, 35)]) (by decide +kernel)
theorem clearDict_wrong6 : ¬Law { fns with clearDict := fun W v d => clearDict_ W (v + 1) d } := fun q => differs (q.clearDict W0 1 [(1, 30), (2, 31), (3, 32), (4, 33), (5, 0), (20, 34), (6, 35)]) (by decide +kernel)
theorem clearDict_wrong7 : ¬Law { fns with clearDict := fun W v d => clearDict_ W v (d.map fun p => if p.2 = W.none then (p.1, p.1) else p) } := fun q => differs (q.clearDict W0 0 [(1, 30), (2, 31), (3, 32), (4, 33), (5, 0), (20, 34), (6, 35)]) (by decide +kernel)

/-! ### _PyModule_Clear(): the dict is taken away; it stays; a missing one becomes an empty one -/
theorem clear_wrong1 : ¬Law { fns with clear := fun W v m s => ((clear_ W v m s).1, s.on m fun r => { r with dict := none }) } := fun q => differ (clear_det q W0 100 s0 0) (by decide +kernel)
theorem clear_wrong2 : ¬Law { fns with clear := fun W v m s => ((clear_ W v m s).1, s) } := fun q => differ (clear_det q W0 100 s0 0) (by decide +kernel)
theorem clear_wrong3 : ¬Law { fns with clear := fun W v m s => clear_ W v m (s.on m fun r => { r with dict := some (r.dict.getD []) }) } := fun q => differ (clear_det q W0 103 s0 0) (by decide +kernel)

/-! ### module_clear(): m_clear is called without the state that it needs; it is not called for the size 0; the dict goes also for another number than 0; the exception is lost; m_clear is not called; the name is left out -/
theorem tpClear_wrong1 : ¬Law { fns with tpClear := fun W m s => tpClear_ W m (s.on m fun r => { r with state := some (r.state.getD []) }) } := fun q => differ (tpClear_det q W0 100 s0) (by decide +kernel)
theorem tpClear_wrong2 : ¬Law { fns with tpClear := fun W m s => if (s.mods m).size = 0 then (0, s.on m fun r => { r with dict := none }) else tpClear_ W m s } := fun q => differ (tpClear_det q W0 103 s0) (by decide +kernel)
theorem tpClear_wrong3 : ¬Law { fns with tpClear := fun W m s => ((tpClear_ W m s).1, (tpClear_ W m s).2.on m fun r => { r with dict := none }) } := fun q => differ (tpClear_det q W0 101 s0) (by decide +kernel)
theorem tpClear_wrong4 : ¬Law { fns with tpClear := fun W m s => tpClear_ { W with unraisable := fun _ _ s => s } m s } := fun q => differ (tpClear_det q W0 101 s0) (by decide +kernel)
theorem tpClear_wrong5 : ¬Law { fns with tpClear := fun _ m s => (0, s.on m fun r => { r with dict := none }) } := fun q => differ (tpClear_det q W0 101 s0) (by decide +kernel)
theorem tpClear_wrong6 : ¬Law { fns with tpClear := fun W m s => tpClear_ { W with unraisable := fun e _ s => W.unraisable e (cs "Exception ignored in m_clear of module") s } m s } := fun q => differ (tpClear_det q W0 101 s0) (by decide +kernel)
end PyLean.CoreLibs.Mdf.Wrong
