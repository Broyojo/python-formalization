import PyLean.TextLibs.Hsl.Model
import PyLean.TextLibs.Sbi.Model
import PyLean.TextLibs.Lcl.Model

/-! Lib/_colorize.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- `d[k] = v` for a dict of the function's own, whose members stand in order -/
def clzPut (k v : V) : List (V × V) → List (V × V) | [] => [(k, v)] | p :: l => if sameVal p.1 k = true then (p.1, v) :: l else p :: clzPut k v l
/-- The keywords of `**d` -/
def clzKw (l : List (V × V)) : Option Names := l.mapM fun p => (hmaText p.1).map fun t => (t, p.2)
/-- The dict that has for each name of self.__dataclass_fields__ the attribute of self (:139-141, :145-147) -/
def clzState (o : V) : L (List (V × V)) := do let d ← rd o "__dataclass_fields__"; (forL d [] fun l n => (do let v ← fn "getattr" [o, n] []; return clzPut n v l)) >>= fun l => return l
def ClzState (o : V) (w : World) (s : S) (y : R (List (V × V))) : Prop := ReadP o "__dataclass_fields__" w s y fun d s => For d [] (fun l n s z' => On (w.ask "getattr" [o, n] s []) z' fun v s => z' = (.ok (clzPut n v l), s)) w s y fun l s => y = (.ok (l), s)
theorem clzState_iff {o w s y} : ClzState o w s y ↔ Gives (clzState o) w s y := by
  unfold ClzState clzState; exact step_iff (fun _ h => readP_iff h) fun _ _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- ThemeSection.__post_init__(self) (:138-142) -/
def clzInit (o : V) : L V := do let l ← clzState o; let _ ← fn "super().__setattr__" [st "_name_to_value", V.list [cls "__getitem__", dictOf l]] []; return V.none
def ClzInit (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (ClzState o w s) y fun l s => On (w.ask "super().__setattr__" [st "_name_to_value", V.list [cls "__getitem__", dictOf l]] s []) y fun _ s => y = (.ok (V.none), s)
theorem clzInit_iff {o w s y} : ClzInit o w s y ↔ Gives (clzInit o) w s y := by
  unfold ClzInit clzInit; exact behind_iff (fun _ => clzState_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- c(**d) for a dict d with the members l -/
def clzCall (c : V) (l : List (V × V)) : L V := optL (clzKw l) (fun k => (app c [] k >>= fun r => return r)) (fail (typeX (cs "keywords must be strings")))
def ClzCall (c : V) (l : List (V × V)) (w : World) (s : S) (y : R V) : Prop := (∀ k, (clzKw l) = some k → Called c [] k w s y fun r s => y = (.ok (r), s)) ∧ ((clzKw l) = none → y = (.error (typeX (cs "keywords must be strings")), s))
theorem clzCall_iff {c l w s y} : ClzCall c l w s y ↔ Gives (clzCall c l) w s y := by
  unfold ClzCall clzCall; exact optL_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (gives_raise)
/-- ThemeSection.copy_with(self, **kwargs) (:144-149) -/
def clzCopy (o : V) (k : Names) : L V := do let l ← clzState o; let t ← fn "type" [o] []; clzCall t (k.foldl (fun l p => clzPut (.str p.1) p.2 l) l)
def ClzCopy (o : V) (k : Names) (w : World) (s : S) (y : R V) : Prop := Behind (ClzState o w s) y fun l s => On (w.ask "type" [o] s []) y fun t s => ClzCall t (k.foldl (fun l p => clzPut (.str p.1) p.2 l) l) w s y
theorem clzCopy_iff {o k w s y} : ClzCopy o k w s y ↔ Gives (clzCopy o k) w s y := by
  unfold ClzCopy clzCopy; exact behind_iff (fun _ => clzState_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => clzCall_iff
/-- ThemeSection.no_colors(cls) (:152-156) -/
def clzPlain (c : V) : L V := do let d ← rd c "__dataclass_fields__"; let l ← forL d [] fun l n => (return clzPut n (st "") l); clzCall c l
def ClzPlain (c : V) (w : World) (s : S) (y : R V) : Prop := ReadP c "__dataclass_fields__" w s y fun d s => For d [] (fun l n s z' => z' = (.ok (clzPut n (st "") l), s)) w s y fun l s => ClzCall c l w s y
theorem clzPlain_iff {c w s y} : ClzPlain c w s y ↔ Gives (clzPlain c) w s y := by
  unfold ClzPlain clzPlain; exact step_iff (fun _ h => readP_iff h) fun _ _ => for_iff (fun _ _ _ _ => gives_pure) fun _ _ => clzCall_iff
/-- ThemeSection.__getitem__(self, key) (:158-159) -/
def clzGet (a : V × V) : L V := me a.1 "_name_to_value" [a.2] [] >>= fun v => return v
def ClzGet (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_name_to_value" [a.2] [] w s y fun v s => y = (.ok (v), s)
theorem clzGet_iff {a w s y} : ClzGet a w s y ↔ Gives (clzGet a) w s y := by
  unfold ClzGet clzGet; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- ThemeSection.__len__(self) (:161-162) -/
def clzLen (o : V) : L V := do let d ← rd o "__dataclass_fields__"; let n ← lift (lenZ d); return .int n
def ClzLen (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__dataclass_fields__" w s y fun d s => LenZ d w s y fun n s => y = (.ok (.int n), s)
theorem clzLen_iff {o w s y} : ClzLen o w s y ↔ Gives (clzLen o) w s y := by
  unfold ClzLen clzLen; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure
/-- ThemeSection.__iter__(self) (:164-165) -/
def clzIter (o : V) : L V := do let d ← rd o "__dataclass_fields__"; fn "iter" [d] [] >>= fun i => return i
def ClzIter (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__dataclass_fields__" w s y fun d s => On (w.ask "iter" [d] s []) y fun i s => y = (.ok (i), s)
theorem clzIter_iff {o w s y} : ClzIter o w s y ↔ Gives (clzIter o) w s y := by
  unfold ClzIter clzIter; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- The fields of Theme and their classes (:466-479) -/
def clzFields : List (String × String) := [("argparse", "Argparse"), ("ast", "Ast"), ("calendar", "Calendar"), ("difflib", "Difflib"), ("fancycompleter", "FancyCompleter"), ("http_server", "HttpServer"), ("live_profiler", "LiveProfiler"), ("pickletools", "Pickletools"), ("profiler_dump", "ProfilerDump"), ("syntax", "Syntax"), ("timeit", "Timeit"), ("tokenize", "Tokenize"), ("traceback", "Traceback"), ("unittest", "Unittest")]
/-- What was given for the field of this name, where l has a place for each field in their order -/
def clzGiven (l : List (Option V)) (x : V) : Option V := ((clzFields.zip l).find? fun p => decide (st p.1.1 = x)).bind (·.2)
def clzName (x : V) : T := (hmaText x).getD []
/-- `x or self.x`, where x is None when it was not given -/
def clzSection (o : V) (g : Option V) (x : V) : L V := do let v := dflt g .none; let b ← lift (truthM v); if b = true then return v else fn "getattr" [o, x] [] >>= fun v => return v
def ClzSection (o : V) (g : Option V) (x : V) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg g .none v → Truth v w s y fun b s => (b = true → y = (.ok (v), s)) ∧ (¬b = true → On (w.ask "getattr" [o, x] s []) y fun v s => y = (.ok (v), s))
theorem clzSection_iff {o g x w s y} : ClzSection o g x w s y ↔ Gives (clzSection o g x) w s y := by
  unfold ClzSection clzSection; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))
/-- Theme.copy_with(self, *, argparse=None, ..., unittest=None) (:481-519) -/
def clzTheme (o : V) (gs : List (Option V)) : L V := do let t ← fn "type" [o] []; let k ← forL (V.list (clzFields.map fun p => st p.1)) [] fun k x => (do let v ← clzSection o (clzGiven gs x) x; return (k ++ [(clzName x, v)])); app t [] k >>= fun r => return r
def ClzTheme (o : V) (gs : List (Option V)) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s []) y fun t s => For (V.list (clzFields.map fun p => st p.1)) [] (fun k x s z' => Behind (ClzSection o (clzGiven gs x) x w s) z' fun v s => z' = (.ok ((k ++ [(clzName x, v)])), s)) w s y fun k s => Called t [] k w s y fun r s => y = (.ok (r), s)
theorem clzTheme_iff {o gs w s y} : ClzTheme o gs w s y ↔ Gives (clzTheme o gs) w s y := by
  unfold ClzTheme clzTheme; exact step_iff (fun _ h => on_iff h) fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => clzSection_iff) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- Theme.no_colors(cls) (:522-544) -/
def clzBare (c : V) : L V := do let k ← forL (V.list (clzFields.map fun p => V.list [st p.1, cls p.2])) [] fun k x => (do let n ← lift (itemAt x 0); let q ← lift (itemAt x 1); let v ← me q "no_colors" [] []; return (k ++ [(clzName n, v)])); app c [] k >>= fun r => return r
def ClzBare (c : V) (w : World) (s : S) (y : R V) : Prop := For (V.list (clzFields.map fun p => V.list [st p.1, cls p.2])) [] (fun k x s z' => ItemAt x 0 w s z' fun n s => ItemAt x 1 w s z' fun q s => MethK q "no_colors" [] [] w s z' fun v s => z' = (.ok ((k ++ [(clzName n, v)])), s)) w s y fun k s => Called c [] k w s y fun r s => y = (.ok (r), s)
theorem clzBare_iff {c w s y} : ClzBare c w s y ↔ Gives (clzBare c) w s y := by
  unfold ClzBare clzBare; exact for_iff (fun _ _ _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- get_colors(colorize=False, *, file=None) (:547-553) -/
def clzColors (colorize file : Option V) : L V := do let c := dflt colorize (.bool false); let f := dflt file .none; let b ← lift (truthM c); if b = true then fn "ANSIColors" [] [] >>= fun r => return r else do let b ← askF "can_colorize" [] [(cs "file", f)]; if b = true then fn "ANSIColors" [] [] >>= fun r => return r else return cls "NoColors"
def ClzColors (colorize file : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ c, Arg colorize (.bool false) c → ∀ f, Arg file .none f → Truth c w s y fun b s => (b = true → On (w.ask "ANSIColors" [] s []) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → Behind (AskF "can_colorize" [] [(cs "file", f)] w s) y fun b s => (b = true → On (w.ask "ANSIColors" [] s []) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.ok (cls "NoColors"), s)))
theorem clzColors_iff {colorize file w s y} : ClzColors colorize file w s y ↔ Gives (clzColors colorize file) w s y := by
  unfold ClzColors clzColors; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure))))
/-- The numbers of the codes of ANSIColors, each once (:15-66) -/
def clzNumbers : List String := ["0", "30", "34", "36", "32", "90", "35", "31", "37", "33", "1", "1;30", "1;34", "1;36", "1;32", "1;35", "1;31", "1;37", "1;33", "94", "96", "92", "95", "91", "97", "93", "40", "44", "46", "42", "45", "41", "47", "43", "100", "104", "106", "102", "105", "101", "107", "103"]
/-- The members of ColorCodes -/
def clzCodes : List T := clzNumbers.map fun n => 27 :: 91 :: (cs n ++ [109])
/-- t.replace(p, "") for a text p that is not empty; n is the number of the characters that go out of a find -/
def clzDrop (p : T) : Nat → T → T | _, [] => [] | n + 1, _ :: r => clzDrop p n r | 0, c :: r => if p <+: c :: r then clzDrop p (p.length - 1) r else c :: clzDrop p 0 r
/-- `text.replace(code, "")` -/
def clzWithout (v c : V) : L V := optL (hmaText v) (fun t => (return .str (clzDrop (clzName c) 0 t))) (do if (rawIn v).isSome = true then fail (typeX (cs "a bytes-like object is required, not 'str'")) else do if isObj v = true then me v "replace" [c, st ""] [] >>= fun v => return v else fail (builtinX "AttributeError" [] (cs "'" ++ kindName v ++ cs "' object has no attribute 'replace'")))
def ClzWithout (v c : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (hmaText v) = some t → y = (.ok (.str (clzDrop (clzName c) 0 t)), s)) ∧ ((hmaText v) = none → ((rawIn v).isSome = true → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬((rawIn v).isSome = true) → (isObj v = true → MethK v "replace" [c, st ""] [] w s y fun v s => y = (.ok (v), s)) ∧ (¬(isObj v = true) → y = (.error (builtinX "AttributeError" [] (cs "'" ++ kindName v ++ cs "' object has no attribute 'replace'")), s))))
theorem clzWithout_iff {v c w s y} : ClzWithout v c w s y ↔ Gives (clzWithout v c) w s y := by
  unfold ClzWithout clzWithout; exact optL_iff (fun _ => gives_pure) (gives_if (gives_raise) (gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_raise)))
/-- decolor(text) (:556-560) -/
def clzDecolor (order : List T → List T) (v : V) : L V := (forL (V.list ((order clzCodes).map .str)) v fun v c => (clzWithout v c >>= fun v => return v)) >>= fun v => return v
def ClzDecolor (order : List T → List T) (v : V) (w : World) (s : S) (y : R V) : Prop := For (V.list ((order clzCodes).map .str)) v (fun v c s z' => Behind (ClzWithout v c w s) z' fun v s => z' = (.ok (v), s)) w s y fun v s => y = (.ok (v), s)
theorem clzDecolor_iff {order v w s y} : ClzDecolor order v w s y ↔ Gives (clzDecolor order v) w s y := by
  unfold ClzDecolor clzDecolor; exact for_iff (fun _ _ _ _ => behind_iff (fun _ => clzWithout_iff) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- _safe_getenv(k) inside can_colorize(), with fallback=None (:565-570) -/
def clzEnv (k : String) : L V := do match ← tryL (α := V) (fn "os.environ.get" [st k, .none] [] >>= fun v => return v) ["Exception"] with | .inl _e => (return V.none) | .inr v => (return v)
def ClzEnv (k : String) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "os.environ.get" [st k, .none] s []) z' fun v s => z' = (.ok (v), s)) ["Exception"] y (fun _e s => y = (.ok (V.none), s)) (fun v s => y = (.ok (v), s))
theorem clzEnv_iff {k w s y} : ClzEnv k w s y ↔ Gives (clzEnv k) w s y := by
  unfold ClzEnv clzEnv; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- The truth of _safe_getenv(k) -/
def clzSet (k : String) : L Bool := do let v ← clzEnv k; lift (truthM v) >>= fun b => return b
def ClzSet (k : String) (w : World) (s : S) (y : R Bool) : Prop := Behind (ClzEnv k w s) y fun v s => Truth v w s y fun b s => y = (.ok (b), s)
theorem clzSet_iff {k w s y} : ClzSet k w s y ↔ Gives (clzSet k) w s y := by
  unfold ClzSet clzSet; exact behind_iff (fun _ => clzEnv_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- _safe_getenv(k) == t -/
def clzIs (k t : String) : L Bool := do let v ← clzEnv k; let b ← lift (eqZ v (st t)); lift (truthM b) >>= fun b => return b
def ClzIs (k t : String) (w : World) (s : S) (y : R Bool) : Prop := Behind (ClzEnv k w s) y fun v s => EqZ w y v (st t) s fun b s => Truth b w s y fun b s => y = (.ok (b), s)
theorem clzIs_iff {k t w s y} : ClzIs k t w s y ↔ Gives (clzIs k t) w s y := by
  unfold ClzIs clzIs; exact behind_iff (fun _ => clzEnv_iff) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- :575-579: what PYTHON_COLORS says -/
def clzOwn (_u : Unit) : L (Option Bool) := do let f ← rd (cls "sys") "flags"; let b ← flagL f "ignore_environment"; if b = true then return none else do let b ← clzIs "PYTHON_COLORS" "0"; if b = true then return some false else do let b ← clzIs "PYTHON_COLORS" "1"; if b = true then return some true else return none
def ClzOwn (_u : Unit) (w : World) (s : S) (y : R (Option Bool)) : Prop := ReadP (cls "sys") "flags" w s y fun f s => Behind (FlagL f "ignore_environment" w s) y fun b s => (b = true → y = (.ok (none), s)) ∧ (¬b = true → Behind (ClzIs "PYTHON_COLORS" "0" w s) y fun b s => (b = true → y = (.ok (some false), s)) ∧ (¬b = true → Behind (ClzIs "PYTHON_COLORS" "1" w s) y fun b s => (b = true → y = (.ok (some true), s)) ∧ (¬b = true → y = (.ok (none), s))))
theorem clzOwn_iff {_u w s y} : ClzOwn _u w s y ↔ Gives (clzOwn _u) w s y := by
  unfold ClzOwn clzOwn; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => clzIs_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => clzIs_iff) fun _ _ => gives_if (gives_pure) (gives_pure)))
/-- :592-599: may a terminal of Windows have colors? True on other systems. -/
def clzWin (_u : Unit) : L Bool := do let p ← rd (cls "sys") "platform"; let b ← lift (eqZ p (st "win32")); let b ← lift (truthM b); if b = true then do match ← tryL (α := Bool) (do let n ← fn "import" [st "nt"] []; askB n "_supports_virtual_terminal" [] [] >>= fun b => return b) ["ImportError", "AttributeError"] with | .inl _e => (return false) | .inr b => (return b) else return true
def ClzWin (_u : Unit) (w : World) (s : S) (y : R Bool) : Prop := ReadP (cls "sys") "platform" w s y fun p s => EqZ w y p (st "win32") s fun b s => Truth b w s y fun b s => (b = true → Caught (fun z' : R Bool => On (w.ask "import" [st "nt"] s []) z' fun n s => Behind (AskB n "_supports_virtual_terminal" [] [] w s) z' fun b s => z' = (.ok (b), s)) ["ImportError", "AttributeError"] y (fun _e s => y = (.ok (false), s)) (fun b s => y = (.ok (b), s))) ∧ (¬b = true → y = (.ok (true), s))
theorem clzWin_iff {_u w s y} : ClzWin _u w s y ↔ Gives (clzWin _u) w s y := by
  unfold ClzWin clzWin; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)) (gives_pure)
/-- :601-604 -/
def clzTty (f : V) : L V := do match ← tryL (α := V) (do let d ← me f "fileno" [] []; fn "os.isatty" [d] [] >>= fun r => return r) ["OSError"] with | .inl e => (do let b ← lift (Ut.hasM f "isatty"); if b = true then me f "isatty" [] (handling e) >>= fun r => return r else return .bool false) | .inr r => (return r)
def ClzTty (f : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => MethK f "fileno" [] [] w s z' fun d s => On (w.ask "os.isatty" [d] s []) z' fun r s => z' = (.ok (r), s)) ["OSError"] y (fun e s => Ut.Has f "isatty" w s y fun b s => (b = true → MethK f "isatty" [] (handling e) w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.ok (.bool false), s))) (fun r s => y = (.ok (r), s))
theorem clzTty_iff {f w s y} : ClzTty f w s y ↔ Gives (clzTty f) w s y := by
  unfold ClzTty clzTty; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => Ut.has_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)) (fun _ _ => gives_pure)
/-- :589-604 -/
def clzFile (f : V) : L V := do let b ← lift (Ut.hasM f "fileno"); if b = true then do let b ← clzWin (); if b = true then clzTty f else return .bool false else return .bool false
def ClzFile (f : V) (w : World) (s : S) (y : R V) : Prop := Ut.Has f "fileno" w s y fun b s => (b = true → Behind (ClzWin () w s) y fun b s => (b = true → ClzTty f w s y) ∧ (¬b = true → y = (.ok (.bool false), s))) ∧ (¬b = true → y = (.ok (.bool false), s))
theorem clzFile_iff {f w s y} : ClzFile f w s y ↔ Gives (clzFile f) w s y := by
  unfold ClzFile clzFile; exact step_iff (fun _ h => Ut.has_iff h) fun _ _ => gives_if (behind_iff (fun _ => clzWin_iff) fun _ _ => gives_if (clzTty_iff) (gives_pure)) (gives_pure)
/-- :580-604, where on is COLORIZE -/
def clzRest (on f : V) : L V := do let b ← clzSet "NO_COLOR"; if b = true then return .bool false else do let b ← lift (truthM on); if b = true then do let b ← clzSet "FORCE_COLOR"; if b = true then return .bool true else do let b ← clzIs "TERM" "dumb"; if b = true then return .bool false else clzFile f else return .bool false
def ClzRest (on f : V) (w : World) (s : S) (y : R V) : Prop := Behind (ClzSet "NO_COLOR" w s) y fun b s => (b = true → y = (.ok (.bool false), s)) ∧ (¬b = true → Truth on w s y fun b s => (b = true → Behind (ClzSet "FORCE_COLOR" w s) y fun b s => (b = true → y = (.ok (.bool true), s)) ∧ (¬b = true → Behind (ClzIs "TERM" "dumb" w s) y fun b s => (b = true → y = (.ok (.bool false), s)) ∧ (¬b = true → ClzFile f w s y))) ∧ (¬b = true → y = (.ok (.bool false), s)))
theorem clzRest_iff {on f w s y} : ClzRest on f w s y ↔ Gives (clzRest on f) w s y := by
  unfold ClzRest clzRest; exact behind_iff (fun _ => clzSet_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => clzSet_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => clzIs_iff) fun _ _ => gives_if (gives_pure) (clzFile_iff))) (gives_pure))
/-- `if file is None: file = sys.stdout` -/
def clzStream (f : V) : L V := do if f = .none then rd (cls "sys") "stdout" >>= fun f => return f else return f
def ClzStream (f : V) (w : World) (s : S) (y : R V) : Prop := (f = .none → ReadP (cls "sys") "stdout" w s y fun f s => y = (.ok (f), s)) ∧ (¬f = .none → y = (.ok (f), s))
theorem clzStream_iff {f w s y} : ClzStream f w s y ↔ Gives (clzStream f) w s y := by
  unfold ClzStream clzStream; exact gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (gives_pure)
/-- can_colorize(*, file=None) (:563-604), where on is COLORIZE -/
def clzCan (on : V) (file : Option V) : L V := do let f := dflt file .none; let f ← clzStream f; let o ← clzOwn (); optL o (fun b => (return .bool b)) (clzRest on f)
def ClzCan (on : V) (file : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg file .none f → Behind (ClzStream f w s) y fun f s => Behind (ClzOwn () w s) y fun o s => (∀ b, o = some b → y = (.ok (.bool b), s)) ∧ (o = none → ClzRest on f w s y)
theorem clzCan_iff {on file w s y} : ClzCan on file w s y ↔ Gives (clzCan on file) w s y := by
  unfold ClzCan clzCan; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => clzStream_iff) fun _ _ => behind_iff (fun _ => clzOwn_iff) fun _ _ => optL_iff (fun _ => gives_pure) (clzRest_iff))
structure ClzThemeBy where
  file : Option V := none
  color : Option V := none
  plain : Option V := none
/-- get_theme(*, tty_file=None, force_color=False, force_no_color=False) (:614-635), where theme is _theme -/
def clzPick (theme : V) (a : ClzThemeBy) : L V := do let f := dflt a.file .none; let c := dflt a.color (.bool false); let n := dflt a.plain (.bool false); let b ← lift (truthM c); if b = true then return theme else do let b ← lift (truthM n); if b = true then return cls "theme_no_color" else do let b ← askF "can_colorize" [] [(cs "file", f)]; if b = true then return theme else return cls "theme_no_color"
def ClzPick (theme : V) (a : ClzThemeBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.file .none f → ∀ c, Arg a.color (.bool false) c → ∀ n, Arg a.plain (.bool false) n → Truth c w s y fun b s => (b = true → y = (.ok (theme), s)) ∧ (¬b = true → Truth n w s y fun b s => (b = true → y = (.ok (cls "theme_no_color"), s)) ∧ (¬b = true → Behind (AskF "can_colorize" [] [(cs "file", f)] w s) y fun b s => (b = true → y = (.ok (theme), s)) ∧ (¬b = true → y = (.ok (cls "theme_no_color"), s))))
theorem clzPick_iff {theme a w s y} : ClzPick theme a w s y ↔ Gives (clzPick theme a) w s y := by
  unfold ClzPick clzPick; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (gives_pure) (gives_pure))))))
/-- isinstance(t, Theme) -/
def clzIsTheme (t : V) : L Bool := do if isObj t = true then askF "isinstance" [t, cls "Theme"] [] >>= fun b => return b else return false
def ClzIsTheme (t : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj t = true → Behind (AskF "isinstance" [t, cls "Theme"] [] w s) y fun b s => y = (.ok (b), s)) ∧ (¬(isObj t = true) → y = (.ok (false), s))
theorem clzIsTheme_iff {t w s y} : ClzIsTheme t w s y ↔ Gives (clzIsTheme t) w s y := by
  unfold ClzIsTheme clzIsTheme; exact gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_pure) (gives_pure)
/-- set_theme(t) (:638-644) -/
def clzTake (t : V) : L V := do let b ← clzIsTheme t; if b = true then do let _ ← sets (cls "_colorize") "_theme" t; return V.none else do let x ← lift (fmtA t); fail (valueX (cs "Expected Theme object, found " ++ x))
def ClzTake (t : V) (w : World) (s : S) (y : R V) : Prop := Behind (ClzIsTheme t w s) y fun b s => (b = true → Put (cls "_colorize") "_theme" t w s y fun s => y = (.ok (V.none), s)) ∧ (¬b = true → FmtA t w s y fun x s => y = (.error (valueX (cs "Expected Theme object, found " ++ x)), s))
theorem clzTake_iff {t w s y} : ClzTake t w s y ↔ Gives (clzTake t) w s y := by
  unfold ClzTake clzTake; exact behind_iff (fun _ => clzIsTheme_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_raise)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

