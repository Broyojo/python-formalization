import PyLean.TextLibs.Tmt.Model
import PyLean.TextLibs.Cod.Model
import PyLean.TextLibs.Aio.Shown

/-! Lib/_sitebuiltins.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Quitter.__init__(self, name, eof) (:14-16) -/
def sbiMake (a : V × V × V) : L V := do let _ ← sets a.1 "name" a.2.1; let _ ← sets a.1 "eof" a.2.2; return V.none
def SbiMake (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "name" a.2.1 w s y fun s => Put a.1 "eof" a.2.2 w s y fun s => y = (.ok (V.none), s)
theorem sbiMake_iff {a w s y} : SbiMake a w s y ↔ Gives (sbiMake a) w s y := by
  unfold SbiMake sbiMake; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- Quitter.__repr__(self) (:17-18) -/
def sbiRepr (o : V) : L V := do let n ← rd o "name"; let n ← lift (strA n); let e ← rd o "eof"; let e ← lift (strA e); return .str (cs "Use " ++ (n ++ (cs "() or " ++ (e ++ cs " to exit"))))
def SbiRepr (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "name" w s y fun n s => StrA n w s y fun n s => ReadP o "eof" w s y fun e s => StrA e w s y fun e s => y = (.ok (.str (cs "Use " ++ (n ++ (cs "() or " ++ (e ++ cs " to exit"))))), s)
theorem sbiRepr_iff {o w s y} : SbiRepr o w s y ↔ Gives (sbiRepr o) w s y := by
  unfold SbiRepr sbiRepr; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => gives_pure
/-- `raise SystemExit(code)` -/
def sbiBye (c : V) : L V := do let e ← fn "SystemExit" [c] []; raiseE e
def SbiBye (c : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "SystemExit" [c] s []) y fun e s => RaiseE e s y
theorem sbiBye_iff {c w s y} : SbiBye c w s y ↔ Gives (sbiBye c) w s y := by
  unfold SbiBye sbiBye; exact step_iff (fun _ h => on_iff h) fun _ _ => raiseE_iff
/-- Quitter.__call__(self, code=None) (:19-26) -/
def sbiExit (a : V × Option V) : L V := do let c := dflt a.2 .none; match ← tryL (α := V) (do let i ← rd (cls "sys") "stdin"; let _ ← me i "close" [] []; return V.none) ["BaseException"] with | .inl _e => (sbiBye c) | .inr _v => (sbiBye c)
def SbiExit (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ c, Arg a.2 .none c → Caught (fun z' : R V => ReadP (cls "sys") "stdin" w s z' fun i s => MethK i "close" [] [] w s z' fun _ s => z' = (.ok (V.none), s)) ["BaseException"] y (fun _e s => SbiBye c w s y) (fun _v s => SbiBye c w s y)
theorem sbiExit_iff {a w s y} : SbiExit a w s y ↔ Gives (sbiExit a) w s y := by
  unfold SbiExit sbiExit; exact (one_iff fun _ => arg_iff).trans (caught_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => sbiBye_iff) (fun _ _ => sbiBye_iff))
structure SbiPrinterBy where
  self : V
  name : V
  data : V
  files : Option V := none
  dirs : Option V := none
/-- _Printer.__init__(self, name, data, files=(), dirs=()) (:35-42) -/
def sbiPrinter (a : SbiPrinterBy) : L V := do let f := dflt a.files (V.list []); let d := dflt a.dirs (V.list []); let _ ← fn "import" [st "os"] []; let _ ← sets a.self "_Printer__name" a.name; let _ ← sets a.self "_Printer__data" a.data; let l ← lift (newM 0 (V.list [])); let _ ← sets a.self "_Printer__lines" l; let l ← forL d ([] : List V) fun l x => ((forL f l fun l z => (do let p ← fn "os.path.join" [x, z] []; return l ++ [p])) >>= fun l => return l); let l ← lift (newM 0 (V.list l)); let _ ← sets a.self "_Printer__filenames" l; return V.none
def SbiPrinter (a : SbiPrinterBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.files (V.list []) f → ∀ d, Arg a.dirs (V.list []) d → On (w.ask "import" [st "os"] s []) y fun _ s => Put a.self "_Printer__name" a.name w s y fun s => Put a.self "_Printer__data" a.data w s y fun s => NewD (V.list []) s y fun l s => Put a.self "_Printer__lines" l w s y fun s => For d ([] : List V) (fun l x s z' => For f l (fun l z s z' => On (w.ask "os.path.join" [x, z] s []) z' fun p s => z' = (.ok (l ++ [p]), s)) w s z' fun l s => z' = (.ok (l), s)) w s y fun l s => NewD (V.list l) s y fun l s => Put a.self "_Printer__filenames" l w s y fun s => y = (.ok (V.none), s)
theorem sbiPrinter_iff {a w s y} : SbiPrinter a w s y ↔ Gives (sbiPrinter a) w s y := by
  unfold SbiPrinter sbiPrinter; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => for_iff (fun _ _ _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure))
/-- One turn of the loop over the files (:49-54): what data is then, and whether the loop ends -/
def sbiRead (f d : V) : L (V × Bool) := do match ← tryL (α := (V × V)) (do let g ← fn "open" [f] [(cs "encoding", st "utf-8")]; let h ← fn "with" [g] []; return (g, h)) ["OSError"] with | .inl _e => (return (d, false)) | .inr p => (do match ← tryL (α := V) (me p.2 "read" [] [] >>= fun t => return t) ["BaseException"] with | .inl e => (do match ← tryL (α := Bool) (do let r ← fn "with end" [p.1, excObj e] []; lift (truthM r) >>= fun b => return b) ["OSError"] with | .inl _x => (return (d, false)) | .inr b => (do if b = true then return (d, true) else do if e.is "OSError" = true then return (d, false) else fail e)) | .inr t => (do match ← tryL (α := Bool) (do let _ ← fn "with end" [p.1, .none] []; return true) ["OSError"] with | .inl _x => (return (t, false)) | .inr _b => (return (t, true))))
def SbiRead (f d : V) (w : World) (s : S) (y : R (V × Bool)) : Prop := Caught (fun z' : R (V × V) => On (w.ask "open" [f] s [(cs "encoding", st "utf-8")]) z' fun g s => On (w.ask "with" [g] s []) z' fun h s => z' = (.ok ((g, h)), s)) ["OSError"] y (fun _e s => y = (.ok ((d, false)), s)) (fun p s => Caught (fun z' : R V => MethK p.2 "read" [] [] w s z' fun t s => z' = (.ok (t), s)) ["BaseException"] y (fun e s => Caught (fun z' : R Bool => On (w.ask "with end" [p.1, excObj e] s []) z' fun r s => Truth r w s z' fun b s => z' = (.ok (b), s)) ["OSError"] y (fun _x s => y = (.ok ((d, false)), s)) (fun b s => (b = true → y = (.ok ((d, true)), s)) ∧ (¬b = true → (e.is "OSError" = true → y = (.ok ((d, false)), s)) ∧ (¬(e.is "OSError" = true) → y = (.error e, s))))) (fun t s => Caught (fun z' : R Bool => On (w.ask "with end" [p.1, .none] s []) z' fun _ s => z' = (.ok (true), s)) ["OSError"] y (fun _x s => y = (.ok ((t, false)), s)) (fun _b s => y = (.ok ((t, true)), s))))
theorem sbiRead_iff {f d w s y} : SbiRead f d w s y ↔ Gives (sbiRead f d) w s y := by
  unfold SbiRead sbiRead; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_if (gives_pure) (gives_if (gives_pure) (gives_raise)))) (fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)))
/-- The files that are left, and data -/
def sbiTurn (_u : Unit) (p : List V × V) : L ((List V × V) ⊕ V) := optL p.1.head? (fun f => (do let r ← sbiRead f p.2; return if r.2 = true then .inr r.1 else .inl (p.1.tail, r.1))) (return .inr p.2)
def SbiTurn (_u : Unit) (w : World) (p : List V × V) (s : S) (y : R ((List V × V) ⊕ V)) : Prop := (∀ f, p.1.head? = some f → Behind (SbiRead f p.2 w s) y fun r s => y = (.ok (if r.2 = true then .inr r.1 else .inl (p.1.tail, r.1)), s)) ∧ (p.1.head? = none → y = (.ok (.inr p.2), s))
theorem sbiTurn_iff {_u w p s y} : SbiTurn _u w p s y ↔ Gives (sbiTurn _u p) w s y := by
  unfold SbiTurn sbiTurn; exact optL_iff (fun _ => behind_iff (fun _ => sbiRead_iff) fun _ _ => gives_pure) (gives_pure)
/-- :55-56 -/
def sbiData (o d : V) : L V := do let b ← lift (truthM d); if b = true then return d else rd o "_Printer__data" >>= fun d => return d
def SbiData (o d : V) (w : World) (s : S) (y : R V) : Prop := Truth d w s y fun b s => (b = true → y = (.ok (d), s)) ∧ (¬b = true → ReadP o "_Printer__data" w s y fun d s => y = (.ok (d), s))
theorem sbiData_iff {o d w s y} : SbiData o d w s y ↔ Gives (sbiData o d) w s y := by
  unfold SbiData sbiData; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)
/-- `data.split('\n')`, which is a new list for a str (:57) -/
def sbiLines (d : V) : L V := optL (hmaText d) (fun t => (lift (newM 0 (V.list ((tmtLines t).map .str))) >>= fun l => return l)) (tmtSplit d >>= fun l => return l)
def SbiLines (d : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (hmaText d) = some t → NewD (V.list ((tmtLines t).map .str)) s y fun l s => y = (.ok (l), s)) ∧ ((hmaText d) = none → Behind (TmtSplit d w s) y fun l s => y = (.ok (l), s))
theorem sbiLines_iff {d w s y} : SbiLines d w s y ↔ Gives (sbiLines d) w s y := by
  unfold SbiLines sbiLines; exact optL_iff (fun _ => step_iff (fun _ h => newD_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => tmtSplit_iff) fun _ _ => gives_pure)
/-- _Printer.__setup(self) (:44-58) -/
def sbiSetup (o : V) : L V := do let l ← rd o "_Printer__lines"; let b ← lift (truthM l); if b = true then return V.none else do let v ← rd o "_Printer__filenames"; let q ← listL v; let d ← loop (sbiTurn ()) (q, V.none); let d ← sbiData o d; let l ← sbiLines d; let _ ← sets o "_Printer__lines" l; let l ← rd o "_Printer__lines"; let n ← lift (lenZ l); let _ ← sets o "_Printer__linecnt" (.int n); return V.none
def SbiSetup (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_Printer__lines" w s y fun l s => Truth l w s y fun b s => (b = true → y = (.ok (V.none), s)) ∧ (¬b = true → ReadP o "_Printer__filenames" w s y fun v s => ListOf v w s y fun q s => Behind (Runs (SbiTurn () w) (q, V.none) s) y fun d s => Behind (SbiData o d w s) y fun d s => Behind (SbiLines d w s) y fun l s => Put o "_Printer__lines" l w s y fun s => ReadP o "_Printer__lines" w s y fun l s => LenZ l w s y fun n s => Put o "_Printer__linecnt" (.int n) w s y fun s => y = (.ok (V.none), s))
theorem sbiSetup_iff {o w s y} : SbiSetup o w s y ↔ Gives (sbiSetup o) w s y := by
  unfold SbiSetup sbiSetup; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => listOf_iff fun _ _ => behind_iff (fun _ => gives_loop (At := SbiTurn _ w) (step := sbiTurn _) fun _ _ _ => sbiTurn_iff) fun _ _ => behind_iff (fun _ => sbiData_iff) fun _ _ => behind_iff (fun _ => sbiLines_iff) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure)
/-- `"\n".join(self.__lines)` -/
def sbiText (o : V) : L T := do let l ← rd o "_Printer__lines"; let l ← joinH l; let t ← lift (textsM 0 l); return (List.intersperse [10] t).flatten
def SbiText (o : V) (w : World) (s : S) (y : R T) : Prop := ReadP o "_Printer__lines" w s y fun l s => Behind (JoinH l w s) y fun l s => Texts s y 0 l fun t => y = (.ok ((List.intersperse [10] t).flatten), s)
theorem sbiText_iff {o w s y} : SbiText o w s y ↔ Gives (sbiText o) w s y := by
  unfold SbiText sbiText; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => joinH_iff) fun _ _ => step_iff (fun _ h => texts_iff fun _ => h _ _) fun _ _ => gives_pure
/-- _Printer.__repr__(self) (:60-65) -/
def sbiShow (o : V) : L V := do let _ ← me o "_Printer__setup" [] []; let l ← rd o "_Printer__lines"; let n ← lift (lenZ l); let m ← rd o "MAXLINES"; let b ← lift (loM (.int n) m); let b ← lift (truthM b); if b = true then do let t ← sbiText o; return .str t else do let n ← rd o "_Printer__name"; let t ← lift (strA n); let z ← lift (strA n); return .str (cs "Type " ++ (t ++ (cs "() to see the full " ++ (z ++ cs " text"))))
def SbiShow (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_Printer__setup" [] [] w s y fun _ s => ReadP o "_Printer__lines" w s y fun l s => LenZ l w s y fun n s => ReadP o "MAXLINES" w s y fun m s => LoM (.int n) m w s y fun b s => Truth b w s y fun b s => (b = true → Behind (SbiText o w s) y fun t s => y = (.ok (.str t), s)) ∧ (¬b = true → ReadP o "_Printer__name" w s y fun n s => StrA n w s y fun t s => StrA n w s y fun z s => y = (.ok (.str (cs "Type " ++ (t ++ (cs "() to see the full " ++ (z ++ cs " text"))))), s))
theorem sbiShow_iff {o w s y} : SbiShow o w s y ↔ Gives (sbiShow o) w s y := by
  unfold SbiShow sbiShow; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => loM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => sbiText_iff) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => gives_pure)
/-- get_pager: that of _pyrepl.pager, that of pydoc, or none for the one of this function (:68-77) -/
def sbiPager (_u : Unit) : L (Option V) := do match ← tryL (α := V) (fn "import" [st "_pyrepl.pager", st "get_pager"] [] >>= fun g => return g) ["ModuleNotFoundError"] with | .inl e => (do match ← tryL (α := V) (fn "import" [st "pydoc", st "get_pager"] (handling e) >>= fun g => return g) ["ModuleNotFoundError"] with | .inl _x => (return none) | .inr g => (return some g)) | .inr g => (return some g)
def SbiPager (_u : Unit) (w : World) (s : S) (y : R (Option V)) : Prop := Caught (fun z' : R V => On (w.ask "import" [st "_pyrepl.pager", st "get_pager"] s []) z' fun g s => z' = (.ok (g), s)) ["ModuleNotFoundError"] y (fun e s => Caught (fun z' : R V => On (w.ask "import" [st "pydoc", st "get_pager"] s (handling e)) z' fun g s => z' = (.ok (g), s)) ["ModuleNotFoundError"] y (fun _x s => y = (.ok (none), s)) (fun g s => y = (.ok (some g), s))) (fun g s => y = (.ok (some g), s))
theorem sbiPager_iff {_u w s y} : SbiPager _u w s y ↔ Gives (sbiPager _u) w s y := by
  unfold SbiPager sbiPager; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)) (fun _ _ => gives_pure)
/-- _Printer.__call__(self) (:67-83) -/
def sbiCall (o : V) : L V := do let p ← sbiPager (); let _ ← me o "_Printer__setup" [] []; optL p (fun g => (do let f ← app g [] []; let t ← sbiText o; let n ← rd o "_Printer__name"; let _ ← app f [.str t] [(cs "title", n)]; return V.none)) (do let t ← sbiText o; let n ← rd o "_Printer__name"; let _ ← fn "print" [.str t] []; return V.none)
def SbiCall (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (SbiPager () w s) y fun p s => MethK o "_Printer__setup" [] [] w s y fun _ s => (∀ g, p = some g → Called g [] [] w s y fun f s => Behind (SbiText o w s) y fun t s => ReadP o "_Printer__name" w s y fun n s => Called f [.str t] [(cs "title", n)] w s y fun _ s => y = (.ok (V.none), s)) ∧ (p = none → Behind (SbiText o w s) y fun t s => ReadP o "_Printer__name" w s y fun n s => On (w.ask "print" [.str t] s []) y fun _ s => y = (.ok (V.none), s))
theorem sbiCall_iff {o w s y} : SbiCall o w s y ↔ Gives (sbiCall o) w s y := by
  unfold SbiCall sbiCall; exact behind_iff (fun _ => sbiPager_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => optL_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => sbiText_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => sbiText_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- _Helper.__repr__(self) (:96-98) -/
def sbiHelper (_o : V) : L V := return st "Type help() for interactive help, or help(object) for help about object."
def SbiHelper (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (st "Type help() for interactive help, or help(object) for help about object."), s)
theorem sbiHelper_iff {_o w s y} : SbiHelper _o w s y ↔ Gives (sbiHelper _o) w s y := by
  unfold SbiHelper sbiHelper; exact gives_pure
/-- _Helper.__call__(self, *args, **kwds) (:99-101) -/
def sbiHelp (a : List V × Names) : L V := do let _ ← fn "import" [st "pydoc"] []; fn "pydoc.help" a.1 a.2 >>= fun r => return r
def SbiHelp (a : List V × Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [st "pydoc"] s []) y fun _ s => On (w.ask "pydoc.help" a.1 s a.2) y fun r s => y = (.ok (r), s)
theorem sbiHelp_iff {a w s y} : SbiHelp a w s y ↔ Gives (sbiHelp a) w s y := by
  unfold SbiHelp sbiHelp; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

