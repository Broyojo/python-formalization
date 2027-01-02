import PyLean.TextLibs.Tmt.Model
import PyLean.TextLibs.Aio.ReplMain
import PyLean.TextLibs.Aio.SelLoop

/-! Lib/codeop.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- A text whose lines are all blank or comments -/
def copIdle (t : T) : Bool := (tmtLines t).all fun l => let l := strip l; decide (l = []) || decide (l.head? = some 35)
structure CopBy where
  compiler : V
  source : V
  file : V
  symbol : V
  flags : V
/-- :52-59 -/
def copText (t : T) (m : V) : L T := do if copIdle t = true then do let b ← lift (Ut.neM m (st "eval")); let b ← lift (truthM b); return if b = true then cs "pass" else t else return t
def CopText (t : T) (m : V) (w : World) (s : S) (y : R T) : Prop := (copIdle t = true → NotSame m (st "eval") w s y fun b s => Truth b w s y fun b s => y = (.ok (if b = true then cs "pass" else t), s)) ∧ (¬(copIdle t = true) → y = (.ok (t), s))
theorem copText_iff {t m w s y} : CopText t m w s y ↔ Gives (copText t m) w s y := by
  unfold CopText copText; exact gives_if (step_iff (fun _ h => notSame_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
/-- :64-73; whether the answer is None -/
def copCheck (a : CopBy) (t : T) : L Bool := do match ← tryL (α := V) (app a.compiler [.str t, a.file, a.symbol] [(cs "flags", a.flags)] >>= fun r => return r) ["SyntaxError"] with | .inl e => (do match ← tryL (α := V) (app a.compiler [.str (t ++ [10]), a.file, a.symbol] ((cs "flags", a.flags) :: handling e) >>= fun r => return r) ["SyntaxError"] with | .inl x => (return x.is "_IncompleteInputError") | .inr _v => (return true)) | .inr _v => (return false)
def CopCheck (a : CopBy) (t : T) (w : World) (s : S) (y : R Bool) : Prop := Caught (fun z' : R V => Called a.compiler [.str t, a.file, a.symbol] [(cs "flags", a.flags)] w s z' fun r s => z' = (.ok (r), s)) ["SyntaxError"] y (fun e s => Caught (fun z' : R V => Called a.compiler [.str (t ++ [10]), a.file, a.symbol] ((cs "flags", a.flags) :: handling e) w s z' fun r s => z' = (.ok (r), s)) ["SyntaxError"] y (fun x s => y = (.ok (x.is "_IncompleteInputError"), s)) (fun _v s => y = (.ok (true), s))) (fun _v s => y = (.ok (false), s))
theorem copCheck_iff {a t w s y} : CopCheck a t w s y ↔ Gives (copCheck a t) w s y := by
  unfold CopCheck copCheck; exact caught_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => caught_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)) (fun _ _ => gives_pure)
/-- _maybe_compile(compiler, source, filename, symbol, flags) (:50-75) -/
def copMaybe (a : CopBy) : L V := optL (hmaText a.source) (fun t => (do let t ← copText t a.symbol; let c ← fn "warnings.catch_warnings" [] []; let v ← withO c (fun _g => (do let _ ← fn "warnings.simplefilter" [st "ignore", V.list [cls "SyntaxWarning", cls "DeprecationWarning"]] []; let b ← copCheck a t; return .bool b : L V)); if v = some (V.bool true) then return V.none else app a.compiler [.str t, a.file, a.symbol] [(cs "incomplete_input", .bool false)] >>= fun r => return r)) (do if kindName a.source = cs "bytes" ∨ kindName a.source = cs "bytearray" then fail (typeX (cs "a bytes-like object is required, not 'str'")) else do let _ ← rd a.source "split"; fail badShape)
def CopMaybe (a : CopBy) (w : World) (s : S) (y : R V) : Prop := (∀ t, (hmaText a.source) = some t → Behind (CopText t a.symbol w s) y fun t s => On (w.ask "warnings.catch_warnings" [] s []) y fun c s => Behind (fun z => WithO c (fun _g s z' => On (w.ask "warnings.simplefilter" [st "ignore", V.list [cls "SyntaxWarning", cls "DeprecationWarning"]] s []) z' fun _ s => Behind (CopCheck a t w s) z' fun b s => z' = (.ok (.bool b), s)) w s z) y fun v s => (v = some (V.bool true) → y = (.ok (V.none), s)) ∧ (¬(v = some (V.bool true)) → Called a.compiler [.str t, a.file, a.symbol] [(cs "incomplete_input", .bool false)] w s y fun r s => y = (.ok (r), s))) ∧ ((hmaText a.source) = none → (kindName a.source = cs "bytes" ∨ kindName a.source = cs "bytearray" → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬(kindName a.source = cs "bytes" ∨ kindName a.source = cs "bytearray") → ReadP a.source "split" w s y fun _ s => y = (.error badShape, s)))
theorem copMaybe_iff {a w s y} : CopMaybe a w s y ↔ Gives (copMaybe a) w s y := by
  unfold CopMaybe copMaybe; exact optL_iff (fun _ => behind_iff (fun _ => copText_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => withO_iff fun _ _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => copCheck_iff) fun _ _ => gives_pure) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)) (gives_if (gives_raise) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_raise))
structure CopPlainBy where
  source : V
  file : V
  symbol : V
  more : Option V := none
  flags : Option V := none
/-- _compile(source, filename, symbol, incomplete_input=True, *, flags=0) (:77-81) -/
def copPlain (a : CopPlainBy) : L V := do let i := dflt a.more (.bool true); let g := dflt a.flags (.int 0); let b ← lift (truthM i); if b = true then do let g ← lift (bitM "|=" g (.int 16384)); let g ← lift (bitM "|=" g (.int 512)); fn "compile" [a.source, a.file, a.symbol, g] [] >>= fun r => return r else fn "compile" [a.source, a.file, a.symbol, g] [] >>= fun r => return r
def CopPlain (a : CopPlainBy) (w : World) (s : S) (y : R V) : Prop := ∀ i, Arg a.more (.bool true) i → ∀ g, Arg a.flags (.int 0) g → Truth i w s y fun b s => (b = true → BitM "|=" g (.int 16384) w s y fun g s => BitM "|=" g (.int 512) w s y fun g s => On (w.ask "compile" [a.source, a.file, a.symbol, g] s []) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → On (w.ask "compile" [a.source, a.file, a.symbol, g] s []) y fun r s => y = (.ok (r), s))
theorem copPlain_iff {a w s y} : CopPlain a w s y ↔ Gives (copPlain a) w s y := by
  unfold CopPlain copPlain; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)))
structure CopCommandBy where
  source : V
  file : Option V := none
  symbol : Option V := none
  flags : Option V := none
/-- compile_command(source, filename="<input>", symbol="single", flags=0) (:83-102) -/
def copCommand (a : CopCommandBy) : L V := do let f := dflt a.file (st "<input>"); let m := dflt a.symbol (st "single"); let g := dflt a.flags (.int 0); fn "_maybe_compile" [cls "_compile", a.source, f, m, g] [] >>= fun r => return r
def CopCommand (a : CopCommandBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.file (st "<input>") f → ∀ m, Arg a.symbol (st "single") m → ∀ g, Arg a.flags (.int 0) g → On (w.ask "_maybe_compile" [cls "_compile", a.source, f, m, g] s []) y fun r s => y = (.ok (r), s)
theorem copCommand_iff {a w s y} : CopCommand a w s y ↔ Gives (copCommand a) w s y := by
  unfold CopCommand copCommand; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)))
/-- Compile.__init__(self) (:109-110) -/
def copInit (o : V) : L V := do let _ ← sets o "flags" (.int 16896); return V.none
def CopInit (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "flags" (.int 16896) w s y fun s => y = (.ok (V.none), s)
theorem copInit_iff {o w s y} : CopInit o w s y ↔ Gives (copInit o) w s y := by
  unfold CopInit copInit; exact step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
structure CopCallBy where
  self : V
  source : V
  file : V
  symbol : V
  flags : Option V := none
  kw : Names := []
/-- The flags of __future__.all_feature_names: nested_scopes, generators, division, absolute_import, with_statement, print_function, unicode_literals, barry_as_FLUFL, generator_stop and annotations -/
def copFeatures : List Int := [16, 0, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216]
/-- :114-116 -/
def copMask (k : Names) (g : V) : L V := do if (k.lookup (cs "incomplete_input")).getD (.bool true) = .bool false then do let g ← lift (bitM "&=" g (.int (-513))); lift (bitM "&=" g (.int (-16385))) >>= fun g => return g else return g
def CopMask (k : Names) (g : V) (w : World) (s : S) (y : R V) : Prop := ((k.lookup (cs "incomplete_input")).getD (.bool true) = .bool false → BitM "&=" g (.int (-513)) w s y fun g s => BitM "&=" g (.int (-16385)) w s y fun g s => y = (.ok (g), s)) ∧ (¬((k.lookup (cs "incomplete_input")).getD (.bool true) = .bool false) → y = (.ok (g), s))
theorem copMask_iff {k g w s y} : CopMask k g w s y ↔ Gives (copMask k g) w s y := by
  unfold CopMask copMask; exact gives_if (step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => gives_pure) (gives_pure)
/-- Compile.__call__(self, source, filename, symbol, flags=0, **kwargs) (:112-123) -/
def copCall (a : CopCallBy) : L V := do let g := dflt a.flags (.int 0); let q ← rd a.self "flags"; let g ← lift (bitM "|=" g q); let g ← copMask a.kw g; let c ← fn "compile" [a.source, a.file, a.symbol, g, .bool true] []; let b ← lift (bitM "&" g (.int 1024)); let b ← lift (truthM b); if b = true then return c else do let _ ← forL (V.list (copFeatures.map V.int)) () fun _ x => (do let q ← rd c "co_flags"; let b ← lift (bitM "&" q x); let b ← lift (truthM b); whenL b (do let q ← rd a.self "flags"; let q ← lift (bitM "|=" q x); let _ ← sets a.self "flags" q; return ()) : L Unit); return c
def CopCall (a : CopCallBy) (w : World) (s : S) (y : R V) : Prop := ∀ g, Arg a.flags (.int 0) g → ReadP a.self "flags" w s y fun q s => BitM "|=" g q w s y fun g s => Behind (CopMask a.kw g w s) y fun g s => On (w.ask "compile" [a.source, a.file, a.symbol, g, .bool true] s []) y fun c s => BitM "&" g (.int 1024) w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (c), s)) ∧ (¬b = true → For (V.list (copFeatures.map V.int)) () (fun _ x s z' => ReadP c "co_flags" w s z' fun q s => BitM "&" q x w s z' fun b s => Truth b w s z' fun b s => WhenL b (fun s z' => ReadP a.self "flags" w s z' fun q s => BitM "|=" q x w s z' fun q s => Put a.self "flags" q w s z' fun s => z' = (.ok (()), s)) s z') w s y fun _ s => y = (.ok (c), s))
theorem copCall_iff {a w s y} : CopCall a w s y ↔ Gives (copCall a) w s y := by
  unfold CopCall copCall; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => behind_iff (fun _ => copMask_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (for_iff (fun _ _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => bitM_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure))
/-- CommandCompiler.__init__(self) (:132-133) -/
def copMake (o : V) : L V := do let c ← fn "Compile" [] []; let _ ← sets o "compiler" c; return V.none
def CopMake (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "Compile" [] s []) y fun c s => Put o "compiler" c w s y fun s => y = (.ok (V.none), s)
theorem copMake_iff {o w s y} : CopMake o w s y ↔ Gives (copMake o) w s y := by
  unfold CopMake copMake; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
structure CopAskBy where
  self : V
  source : V
  file : Option V := none
  symbol : Option V := none
/-- CommandCompiler.__call__(self, source, filename="<input>", symbol="single") (:135-154) -/
def copAsk (a : CopAskBy) : L V := do let f := dflt a.file (st "<input>"); let m := dflt a.symbol (st "single"); let c ← rd a.self "compiler"; let d ← rd a.self "compiler"; let g ← rd d "flags"; fn "_maybe_compile" [c, a.source, f, m] [(cs "flags", g)] >>= fun r => return r
def CopAsk (a : CopAskBy) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.file (st "<input>") f → ∀ m, Arg a.symbol (st "single") m → ReadP a.self "compiler" w s y fun c s => ReadP a.self "compiler" w s y fun d s => ReadP d "flags" w s y fun g s => On (w.ask "_maybe_compile" [c, a.source, f, m] s [(cs "flags", g)]) y fun r s => y = (.ok (r), s)
theorem copAsk_iff {a w s y} : CopAsk a w s y ↔ Gives (copAsk a) w s y := by
  unfold CopAsk copAsk; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

