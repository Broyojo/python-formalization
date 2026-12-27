import PyLean.CoreLibs.InspectMod.Frames
import PyLean.CoreLibs.InspectMod.CallArgs

/-! What the registry names for Obj.lean, Frames.lean, Call.lean and CallArgs.lean, with the wrong functions of the last three. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

/-- For every object, whatever it answers. -/
abbrev ForAll (P : ∀ (ω U : Type) (_ : DecidableEq U) (_ : I ω U), Prop) : Prop := ∀ (ω U : Type) (h : DecidableEq U) (W : I ω U), P ω U h W

def IsARow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : I ω U) (c : Cls), Only (IsAIs W c) (isA W c)) ∧ (type_of% isAWrong)
theorem isARow_proven : IsARow := ⟨fun _ _ _ W c => isAE W c, isAWrong⟩
/-- The versions for an interpreter without these types: False, and the object is not looked at. Wrong: True; the test of the other version. -/
def NeverRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (o : U) (s : ω), (isNever o : M ω U Bool) s = (.ok false, s)) ∧ (¬ ∀ (o : Nat) (s : Sm), (pure true : M Sm Nat Bool) s = (.ok false, s)) ∧
  ¬ ∀ (o : Nat) (s : Sm), isA V .member o s = (.ok false, s)
theorem neverRow_proven : NeverRow := ⟨fun _ _ _ _ _ => rfl, fun h => absurd (congrArg (fun r => (r.1 : Except (Exc Nat) Bool)) (h 0 s0)) (by decide +kernel), fun h => absurd (h 22 s0) (by decide +kernel)⟩
def PackageRow : Prop := ForAll (fun _ _ _ W => Only (PackageIs W) (isPackage W)) ∧ (type_of% packageWrong)
theorem packageRow_proven : PackageRow := ⟨fun _ _ _ W => packageE W, packageWrong⟩
def DescrRow : Prop := ForAll (fun _ _ _ W => Only (MethodDescrIs W) (isMethodDescr W) ∧ Only (DataDescrIs W) (isDataDescr W)) ∧ (type_of% methodDescrWrong) ∧ (type_of% dataDescrWrong)
theorem descrRow_proven : DescrRow := ⟨fun _ _ _ W => ⟨methodDescrE W, dataDescrE W⟩, methodDescrWrong, dataDescrWrong⟩
def RoutineRow : Prop := ForAll (fun _ _ _ W => Only (RoutineIs W) (isRoutine W)) ∧ (type_of% routineWrong)
theorem routineRow_proven : RoutineRow := ⟨fun _ _ _ W => routineE W, routineWrong⟩
def AwaitableRow : Prop := ForAll (fun _ _ _ W => Only (AwaitableIs W) (isAwaitable W)) ∧ (type_of% awaitableWrong)
theorem awaitableRow_proven : AwaitableRow := ⟨fun _ _ _ W => awaitableE W, awaitableWrong⟩
def AbstractRow : Prop := ForAll (fun _ _ _ W => Only (AbstractIs W) (isAbstract W)) ∧ (type_of% abstractWrong)
theorem abstractRow_proven : AbstractRow := ⟨fun _ _ _ W => abstractE W, abstractWrong⟩
def SigTestRow : Prop := ForAll (fun _ _ _ W => Only (SigBuiltinIs W) (sigIsBuiltin W) ∧ Only (FunctionlikeIs W) (sigIsFunctionlike W)) ∧ (type_of% sigBuiltinWrong) ∧ (type_of% functionlikeWrong)
theorem sigTestRow_proven : SigTestRow := ⟨fun _ _ _ W => ⟨sigBuiltinE W, functionlikeE W⟩, sigBuiltinWrong, functionlikeWrong⟩
def CodeFlagRow : Prop :=
  (∀ (ω U : Type) (_ : DecidableEq U) (W : I ω U) (n : Nat), Only (CodeFlagIs W n) (hasCodeFlag W n) ∧ Only (fun o => CodeFlagIs W n (o, .generator)) (isGenFunction W n) ∧
    Only (fun o => CodeFlagIs W n (o, .asyncGenerator)) (isAsyncGenFunction W n)) ∧ (type_of% codeFlagWrong) ∧ (type_of% flagFunctionWrong)
theorem codeFlagRow_proven : CodeFlagRow := ⟨fun _ _ _ W n => ⟨codeFlagE W n, genFunctionE W n, asyncGenFunctionE W n⟩, codeFlagWrong, flagFunctionWrong⟩
def CoroMarkRow : Prop :=
  (∀ (ω U : Type) (_ : DecidableEq U) (W : I ω U) (n : Nat), Only (MarkIs W n) (hasMark W n) ∧ Only (CoroFunctionIs W n) (isCoroFunction W n) ∧ Only (MarkCoroIs W) (markCoro W)) ∧ (type_of% markWrong) ∧ (type_of% markCoroWrong)
theorem coroMarkRow_proven : CoroMarkRow := ⟨fun _ _ _ W n => ⟨markE W n, coroFunctionE W n, markCoroE W⟩, markWrong, markCoroWrong⟩
def AttrRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : I ω U) (n : String), Only (AttrIs W n) (attr W n)) ∧ (type_of% attrWrong)
theorem attrRow_proven : AttrRow := ⟨fun _ _ _ W n => attrE W n, attrWrong⟩
def LocalsRow : Prop :=
  (∀ (ω U : Type) (_ : DecidableEq U) (W : I ω U) (c : Cls) (what fr : String), Only (GenLocalsIs W c what fr) (genLocals W c what fr) ∧ Only (CoroLocalsIs W) (coroLocals W)) ∧ (type_of% localsWrong)
theorem localsRow_proven : LocalsRow := ⟨fun _ _ _ W c a b => ⟨genLocalsE W c a b, coroLocalsE W⟩, localsWrong⟩
def DescrGetRow : Prop := ForAll (fun _ _ _ W => Only (DescrGetIs W) (descrGet W)) ∧ (type_of% descrGetWrong)
theorem descrGetRow_proven : DescrGetRow := ⟨fun _ _ _ W => descrGetE W, descrGetWrong⟩
def UnwrapRow : Prop := (∀ (ω U : Type) (_ : DecidableEq U) (W : I ω U) (n : Nat), Only (UnwrapIs' W n) (unwrap W n)) ∧ (type_of% unwrapWrong)
theorem unwrapRow_proven : UnwrapRow := ⟨fun _ _ _ W n => unwrapE W n, unwrapWrong⟩

/-! ### Frames -/

/-- `Traceback.__new__`, :1580-1583, and `FrameInfo.__new__`, :1651-1654: the fields as they are, `positions` None if it is not given; `__repr__`, :1585-1589 and :1656-1660: the reprs of the fields in order, with the names of
the class. `f` is the frame of a FrameInfo. -/
def recNew {A P : Type} (none_ : P) (fields : A) (positions : Option P) : A × P := (fields, positions.getD none_)
def recRepr {ω U : Type} (W : World ω U) (cls : String) (names : List String) (fields : List U) : M ω U PStr := do
  let l ← reprs fields
  pure (cs cls ++ cs "(" ++ join (cs ", ") ((names.zip l).map fun x => cs x.1 ++ cs "=" ++ x.2) ++ cs ")")
where reprs : List U → M ω U (List PStr)
  | [] => pure []
  | a :: l => do let r ← W.repr a; let l ← reprs l; pure (r :: l)
/-- The reprs are asked one after the other. -/
def ReprsAre {ω U β : Type} (W : World ω U) (R : Out (Exc U) ω β) : List U → (List PStr → ω → Prop) → ω → Prop
  | [], k, s => k [] s
  | a :: l, k, s => Then (W.repr a s) R fun r s => ReprsAre W R l (fun l s => k (r :: l) s) s
def RecReprIs {ω U β : Type} (W : World ω U) (cls : String) (names : List String) (fields : List U) (s : ω) (R : Out (Exc U) ω β) (k : PStr → ω → Prop) : Prop :=
  ReprsAre W R fields (fun l s => k (cs cls ++ cs "(" ++ join (cs ", ") ((names.zip l).map fun x => cs x.1 ++ cs "=" ++ x.2) ++ cs ")") s) s
theorem reprs_iff {ω U β : Type} (W : World ω U) (R : Out (Exc U) ω β) : ∀ (l : List U) (k : List PStr → ω → Prop) (s : ω), ReprsAre W R l k s ↔ Then (recRepr.reprs W l s) R k
  | [], k, s => by unfold ReprsAre recRepr.reprs; rw [then_pure]
  | a :: l, k, s => by unfold ReprsAre recRepr.reprs; simp only [then_bind, then_pure, reprs_iff W R l]
theorem recReprE {ω U : Type} (W : World ω U) (cls : String) (names : List String) : Only (RecReprIs W cls names) (recRepr W cls names) := only fun l s R k => by unfold RecReprIs recRepr; simp only [reprs_iff, then_bind, then_pure]
def tbNames : List String := ["filename", "lineno", "function", "code_context", "index", "positions"]
def RecordRow : Prop :=
  (∀ (A P : Type) (n : P) (f : A) (p : P), recNew n f none = (f, n) ∧ recNew n f (some p) = (f, p)) ∧
  (∀ (ω U : Type) (W : World ω U), Only (RecReprIs W "Traceback" tbNames) (recRepr W "Traceback" tbNames) ∧ Only (RecReprIs W "FrameInfo" ("frame" :: tbNames)) (recRepr W "FrameInfo" ("frame" :: tbNames))) ∧
  -- Wrong: positions always None. Without the positions; the order of the fields; without the names; the other class.
  (¬ ∀ (n f p : Nat), ((f, n) : Nat × Nat) = (f, p)) ∧ ¬ Only (RecReprIs T "Traceback" tbNames) (fun l => recRepr T "Traceback" (tbNames.take 5) (l.take 5)) ∧
  ¬ Only (RecReprIs T "Traceback" tbNames) (fun l => recRepr T "Traceback" tbNames l.reverse) ∧ ¬ Only (RecReprIs T "Traceback" tbNames) (recRepr T "FrameInfo" tbNames) ∧
  ¬ Only (RecReprIs T "FrameInfo" ("frame" :: tbNames)) (recRepr T "FrameInfo" (tbNames ++ ["frame"])) ∧ ¬ Only (RecReprIs T "FrameInfo" ("frame" :: tbNames)) (recRepr T "Traceback" ("frame" :: tbNames)) ∧
  ¬ Only (RecReprIs T "FrameInfo" ("frame" :: tbNames)) (fun l => recRepr T "FrameInfo" tbNames l.tail)
theorem recordRow_proven : RecordRow := ⟨fun _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ W => ⟨recReprE W _ _, recReprE W _ _⟩, fun h => absurd (h 0 0 1) (by decide),
  notOnly (recReprE T _ _) [1, 2, 3, 4, 5, 6] {} (by decide +kernel), notOnly (recReprE T _ _) [1, 2, 3, 4, 5, 6] {} (by decide +kernel), notOnly (recReprE T _ _) [1, 2, 3, 4, 5, 6] {} (by decide +kernel),
  notOnly (recReprE T _ _) [1, 2, 3, 4, 5, 6, 7] {} (by decide +kernel), notOnly (recReprE T _ _) [1, 2, 3, 4, 5, 6, 7] {} (by decide +kernel), notOnly (recReprE T _ _) [1, 2, 3, 4, 5, 6, 7] {} (by decide +kernel)⟩

/-- A small outside: 1 is a traceback of the frame 2, 3 is nothing. The code of the frame has the positions `ps`. -/
def Fq (ps : List Pos) : FQ Sm Nat where
  isTb o := op 1 [o] (o = 1)
  isFrame o := op 2 [o] (o = 2)
  tbFrame o := op 3 [o] (o + 1)
  tbLasti o := op 4 [o] 2
  tbLineno o := op 5 [o] (some 3)
  fLineno o := op 6 [o] (some 4)
  fLasti o := op 7 [o] 0
  fCode o := op 8 [o] 9
  coName o := op 9 [o] [70]
  coPositions o := op 10 [o] ps
  repr o := op 11 [o] [60, o]
  fileOf o := op 12 [o] [80]
  source o := op 13 [o] [[1], [2], [3], [4], [5], [6]]
  isOSError e := e == .user 13
def ps2 : List Pos := [(some 4, some 5, some 0, some 1), (some 2, some 3, some 7, some 8)]
/-- Wrong `_get_code_position`: the index is not halved; before the start, the first position; past the end, no position. Wrong `_get_code_position_from_tb`: of the frame itself; the instruction first; always the first. -/
theorem codePosWrong : ¬ Only (CodePosIs (Fq ps2)) (fun i => codePos (Fq ps2) (i.1, 2 * i.2)) ∧ ¬ Only (CodePosIs (Fq ps2)) (fun i => codePos (Fq ps2) (i.1, max 0 i.2)) ∧
    ¬ Only (CodePosIs (Fq ps2)) (fun i => tryX (codePos (Fq ps2) i) fun _ => some (pure (none, none, none, none))) ∧
    ¬ Only (CodePosTbIs (Fq ps2)) (fun tb => do let c ← (Fq ps2).fCode tb; codePos (Fq ps2) (c, ← (Fq ps2).tbLasti tb)) ∧
    ¬ Only (CodePosTbIs (Fq ps2)) (fun tb => do let i ← (Fq ps2).tbLasti tb; codePos (Fq ps2) (← (Fq ps2).fCode (← (Fq ps2).tbFrame tb), i)) ∧
    ¬ Only (CodePosTbIs (Fq ps2)) (fun tb => do let c ← (Fq ps2).fCode (← (Fq ps2).tbFrame tb); let _ ← (Fq ps2).tbLasti tb; codePos (Fq ps2) (c, 0)) :=
  ⟨notOnly (codePosE _) (9, 1) {} (by decide +kernel), notOnly (codePosE _) (9, -1) {} (by decide +kernel), notOnly (codePosE _) (9, 7) {} (by decide +kernel),
    notOnly (codePosTbE _) 1 {} (by decide +kernel), notOnly (codePosTbE _) 1 {} (by decide +kernel), notOnly (codePosTbE _) 1 {} (by decide +kernel)⟩
/-- Wrong `getframeinfo`: the line of the frame of a traceback; the line number of the traceback although there are positions; an OSError of the source passes; the source is looked up without context; what is no frame gives a record. -/
theorem frameInfoWrong : ¬ Only (FrameInfoIs (Fq ps2)) (fun i => do if ← (Fq ps2).isTb i.1 then frameInfo (Fq ps2) (← (Fq ps2).tbFrame i.1, i.2) else frameInfo (Fq ps2) i) ∧
    ¬ Only (FrameInfoIs (Fq ps2)) (fun i => do let r ← frameInfo (Fq ps2) i; pure { r with lineno := some 3 }) ∧ ¬ Only (FrameInfoIs (Fq ps2)) (frameInfo { Fq ps2 with isOSError := fun _ => false }) ∧
    ¬ Only (FrameInfoIs (Fq ps2)) (fun i => do let _ ← (Fq ps2).source 2; frameInfo (Fq ps2) i) ∧ ¬ Only (FrameInfoIs (Fq ps2)) (frameInfo { Fq ps2 with isFrame := fun o => op 2 [o] true }) ∧
    ¬ Only (FrameInfoIs (Fq [(none, none, none, none), (none, some 3, none, none)])) (frameInfo (Fq ps2)) :=
  ⟨notOnly (frameInfoE _) (1, 1) {} (by decide +kernel), notOnly (frameInfoE _) (1, 1) {} (by decide +kernel), notOnly (frameInfoE _) (1, 1) { fail := [13] } (by decide +kernel), notOnly (frameInfoE _) (1, 0) {} (by decide +kernel),
    notOnly (frameInfoE _) (3, 0) {} (by decide +kernel), notOnly (frameInfoE _) (1, 0) {} (by decide +kernel)⟩
/-- The window is the only one with its property; wrong windows: the line is always first; the index is that of the source; nothing is moved at the end. -/
def WindowLaw : Prop :=
  (∀ (l : List PStr) (n ctx : Int), 0 < ctx → 1 ≤ n → n ≤ l.length → ∀ r, WindowIs l n ctx r ↔ r = window l n ctx) ∧
  ¬ WindowIs [[1], [2], [3], [4]] 2 3 ([[2], [3], [4]], 0) ∧ ¬ WindowIs [[1], [2], [3], [4]] 3 3 ([[2], [3], [4]], 2) ∧ ¬ WindowIs [[1], [2], [3], [4]] 4 3 ([[3], [4]], 1)
theorem windowLaw_proven : WindowLaw := by
  refine ⟨fun l n ctx h1 h2 h3 r => ⟨fun h => window_only l n ctx h1 _ _ h (window_is l n ctx h1 h2 h3), fun h => h ▸ window_is l n ctx h1 h2 h3⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (window_only _ 2 3 (by decide) _ _ h (window_is _ 2 3 (by decide) (by decide) (by decide))) (by decide +kernel)
  · exact absurd (window_only _ 3 3 (by decide) _ _ h (window_is _ 3 3 (by decide) (by decide) (by decide))) (by decide +kernel)
  · exact absurd (window_only _ 4 3 (by decide) _ _ h (window_is _ 4 3 (by decide) (by decide) (by decide))) (by decide +kernel)
def FrameInfoRow : Prop :=
  (∀ (ω U : Type) (_ : DecidableEq U) (Q : FQ ω U), Only (CodePosIs Q) (codePos Q) ∧ Only (CodePosTbIs Q) (codePosTb Q) ∧ Only (FrameInfoIs Q) (frameInfo Q)) ∧ (type_of% codePosWrong) ∧ (type_of% frameInfoWrong)
theorem frameInfoRow_proven : FrameInfoRow := ⟨fun _ _ _ Q => ⟨codePosE Q, codePosTbE Q, frameInfoE Q⟩, codePosWrong, frameInfoWrong⟩

/-- The record of one frame for `getouterframes` and of one traceback for `getinnerframes`: that of `getframeinfo`, with the frame. -/
def outerRec {ω U A : Type} (info : U → M ω U A) (o : U) : M ω U (U × A) := do let r ← info o; pure (o, r)
def innerRec {ω U A : Type} (W : I ω U) (info : U → M ω U A) (o : U) : M ω U (U × A) := do let r ← info o; let f ← W.get o "tb_frame"; pure (f, r)
def OuterRecIs {ω U A β : Type} (info : U → M ω U A) (o : U) (s : ω) (R : Out (Exc U) ω β) (k : U × A → ω → Prop) : Prop := Then (info o s) R fun r s => k (o, r) s
def InnerRecIs {ω U A β : Type} (W : I ω U) (info : U → M ω U A) (o : U) (s : ω) (R : Out (Exc U) ω β) (k : U × A → ω → Prop) : Prop := Then (info o s) R fun r s => Then (W.get o "tb_frame" s) R fun f s => k (f, r) s
theorem outerRecE {ω U A : Type} (info : U → M ω U A) : Only (OuterRecIs info) (outerRec info) := only fun o s R k => by unfold OuterRecIs outerRec; simp only [then_bind, then_pure]
theorem innerRecE {ω U A : Type} (W : I ω U) (info : U → M ω U A) : Only (InnerRecIs W info) (innerRec W info) := only fun o s R k => by unfold InnerRecIs innerRec; simp only [then_bind, then_pure]
/-- `currentframe`, :1688-1690, where `has_` is `hasattr(sys, "_getframe")`. -/
def current {ω U : Type} (W : I ω U) (has_ : Bool) : M ω U U := if has_ then W.frame else pure W.none
def FramesRow : Prop :=
  (∀ (ω U : Type) (_ : DecidableEq U) (W : I ω U) (A : Type) (info : U → M ω U A) (record : U → M ω U (U × A)) (next : String) (n : Nat),
    Only (OuterRecIs info) (outerRec info) ∧ Only (InnerRecIs W info) (innerRec W info) ∧ Only (FramesIs' W record next n) (frames W record next n) ∧ Only (TraceIs W info) (fun _ => trace W info) ∧ Only (StackIs W info) (fun _ => stack W info)) ∧
  (∀ (ω U : Type) (W : I ω U) (s : ω), current W true s = W.frame s ∧ current W false s = (.ok W.none, s)) ∧ (type_of% framesWrong) ∧
  ¬ Only (InnerRecIs V (attr V "tb_next")) (outerRec (attr V "tb_next")) ∧ ¬ Only (OuterRecIs (attr V "tb_next")) (innerRec V (attr V "tb_next")) ∧ (¬ ∀ s : Sm, (pure 0 : M Sm Nat Nat) s = V.frame s)
theorem framesRow_proven : FramesRow := ⟨fun _ _ _ W _ info record next n => ⟨outerRecE info, innerRecE W info, framesE W record next n, traceE W info, stackE W info⟩, fun _ _ _ _ => ⟨rfl, rfl⟩, framesWrong,
  notOnly (innerRecE V _) 17 s0 (by decide +kernel), notOnly (outerRecE _) 17 s0 (by decide +kernel), fun h => absurd (h s0) (by decide +kernel)⟩

/-! ### `getargs`, `getargvalues`, `getcallargs` -/

def GetArgsRow : Prop :=
  (∀ U : Type, IsGetArgs (U := U) getArgs) ∧ (∀ (ω U : Type) (r : U → M ω U PStr), Only (NoCodeIs r) (getArgsO r)) ∧ (∀ (ω U L : Type) (l : M ω U L), Only (ArgValuesIs l) (getArgValues l)) ∧ (type_of% getArgsWrong) ∧ (type_of% noCodeWrong)
theorem getArgsRow_proven : GetArgsRow := ⟨fun _ => getArgs_only, fun _ _ r => noCodeE r, fun _ _ _ l => argValuesE l, getArgsWrong, noCodeWrong⟩
def CallErrRow : Prop := (∀ U : Type, OnlyP (MissingIs (U := U)) (fun i => missingArgs i.1 i.2.1 i.2.2.1 i.2.2.2) ∧ IsTooMany (U := U) tooManyArgs) ∧ (type_of% missingWrong) ∧ (type_of% tooManyWrong)
theorem callErrRow_proven : CallErrRow := ⟨fun _ => ⟨missingE, tooManyE⟩, missingWrong, tooManyWrong⟩
/-- For each function that `def` can make, and each call. -/
def IsCallArgs {U : Type} (f : PStr → Spec U → List U → List (PStr × U) → Except (Exc U) (Args U)) : Prop := ∀ n s pos kw, s.Good → (kw.map (·.1)).Nodup → f n s pos kw = callArgsSpec n s pos kw
theorem notCallArgs {f : PStr → Spec Nat → List Nat → List (PStr × Nat) → Except (Exc Nat) (Args Nat)} (n : PStr) (s : Spec Nat) (pos : List Nat) (kw : List (PStr × Nat)) (h1 : s.Good) (h2 : (kw.map (·.1)).Nodup)
    (h : f n s pos kw ≠ callArgsSpec n s pos kw) : ¬ IsCallArgs f := fun h' => h (h' n s pos kw h1 h2)
def sp : Spec Nat := { args := [cs "a", cs "b"], defaults := [7], kwonly := [cs "k"], kwdefaults := [(cs "k", 8)] }
/-- Wrong: a keyword for a parameter with a positional argument wins; the defaults are left out; an unknown keyword is passed over; the positional arguments that are too many are passed over; the keywords come first in the dict. -/
theorem callArgsWrong :
    ¬ IsCallArgs (U := Nat) (fun n s pos kw => (callArgs n s pos []).map fun d => kw.foldl (fun d x => put x.1 (.one x.2) d) d) ∧ ¬ IsCallArgs (U := Nat) (fun n s pos kw => (callArgs n s pos kw).map fun d => d.filter fun x => x.1 ∈ kw.map (·.1)) ∧
    ¬ IsCallArgs (U := Nat) (fun n s pos kw => callArgs n s pos (kw.filter fun x => x.1 ∈ s.args)) ∧ ¬ IsCallArgs (U := Nat) (fun n s pos kw => callArgs n s (pos.take s.args.length) kw) ∧
    ¬ IsCallArgs (U := Nat) (fun n s pos kw => (callArgs n s pos kw).map List.reverse) :=
  ⟨notCallArgs (cs "f") sp [1] [(cs "a", 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel), notCallArgs (cs "f") sp [1] [] (by decide +kernel) (by decide +kernel) (by decide +kernel),
    notCallArgs (cs "f") sp [1] [(cs "z", 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel), notCallArgs (cs "f") sp [1, 2, 3] [] (by decide +kernel) (by decide +kernel) (by decide +kernel),
    notCallArgs (cs "f") sp [1] [] (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
def CallArgsRow : Prop := (∀ U : Type, IsCallArgs (U := U) callArgs) ∧ (type_of% callArgsWrong)
theorem callArgsRow_proven : CallArgsRow := ⟨fun _ n s pos kw h1 h2 => callArgs_eq n s pos kw h1 h2, callArgsWrong⟩
end PyLean.CoreLibs.InspectMod
