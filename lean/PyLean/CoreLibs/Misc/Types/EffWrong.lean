import PyLean.CoreLibs.Misc.Types.EffTape
import PyLean.CoreLibs.Misc.Types.EffSpec2
import PyLean.CoreLibs.Misc.Types.Props

/-!
Wrong functions that the statements about Lib/types.py reject, at least three for each row, most of them ones that an
earlier statement let through. The uniqueness theorems show that nothing but the mirror satisfies a statement, so running
the two in the world of `EffTape.lean` is enough.
-/

namespace PyLean.CoreLibs.Misc.Types.Eff.TTape

open PyLean PyLean.CoreLibs.Functools.Eff PyLean.CoreLibs.Functools.Eff.Tape

/-- Outcome 0 of each operation is an ordinary value, 1 a `ValueError`, 2 an `AttributeError`. -/
def t0 (tape : List Nat) (more : List (String × List String) := []) : TS :=
  ⟨more ++ [("get", ["o2", "!V", "!A"]), ("set", ["ok", "!V", "!A"]), ("call", ["o3", "!V", "!A"]), ("truth", ["True", "!V", "False"]),
    ("__class__", ["o2", "!V", "glob:type", "glob:tuple"]), ("iter", ["o5", "!V"]), ("next", ["stop", "!V", "o3"]), ("len", ["int:1", "!V"]),
    ("item", ["o2", "!V"]), ("binop", ["o2", "!V"]), ("repr", ["str:r", "!V"]), ("sub", ["True", "!V", "False"]), ("prep", ["o0", "!V"]),
    ("abc", ["True", "!V", "False"])], tape, []⟩

abbrev O (s : String) : Ref := ofLab s

/-- Replaced: a base with this script gives `(o3, o4)`. -/
def repl : List (String × List String) :=
  [("__mro_entries__", ["o3"]), ("call:o3", ["tuple:o3,o4"]), ("call:o4", ["tuple:o3,o4"])]

section
variable {σ : Type}

theorem wrongEntry :
    -- the attribute read once; the call without `bases`; a result that is no tuple dropped; an exception of the method
    -- swallowed
    ¬EntryIs (fun {_} W bs b => do
      if ← W.isinst b .cls then return none
      match ← tryE (do let m ← W.getattr b "__mro_entries__"; pure (some m)) W.isAttr (pure none) with
      | none => return none
      | some m => do
        let nb ← W.call m [bs] []
        if !(← W.isinst nb .tuple) then raise (.typeError mroTupleMsg)
        else return some (← W.sliceItems nb, ← W.len nb)) ∧
    ¬EntryIs (fun {_} W _ b => entryE W b b) ∧
    ¬EntryIs (fun {_} W bs b => tryE (entryE W bs b) (fun e => e = .typeError mroTupleMsg) (pure (some ([], 0)))) ∧
    ¬EntryIs (fun {_} W bs b => tryE (entryE W bs b) (fun _ => true) (pure none)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (entry_unique h tape (O "tuple:o2") (O "o2") (t0 [] repl)) (by decide +kernel)
  · exact absurd (entry_unique h tape (O "tuple:o2") (O "o2") (t0 [] repl)) (by decide +kernel)
  · exact absurd (entry_unique h tape (O "tuple:o2") (O "o2") (t0 [])) (by decide +kernel)
  · exact absurd (entry_unique h tape (O "tuple:o2") (O "o2") (t0 [1])) (by decide +kernel)

theorem wrongResolveBases :
    -- always a new tuple; `bases` after a replacement; the caller's list not iterated a second time; an exception swallowed
    ¬ResolveBasesIs (fun {_} W n bs => do let _ ← resolveBases W n bs; let l ← W.listOf bs; W.make (.tuple l)) ∧
    ¬ResolveBasesIs (fun {_} W n bs => do let _ ← resolveBases W n bs; pure bs) ∧
    ¬ResolveBasesIs (fun {_} W n bs => do
      let new ← W.listOf bs
      let a ← loopE W (resolveStep W bs) n (.items new) ⟨0, new, false, 0⟩
      if !a.updated then return bs
      W.make (.tuple a.new)) ∧
    ¬ResolveBasesIs (fun {_} W n bs => tryE (resolveBases W n bs) (fun _ => true) (pure bs)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (resolveBases_unique h tape 9 (O "o2") (t0 [])) (by decide +kernel)
  · exact absurd (resolveBases_unique h tape 9 (O "tuple:o2") (t0 [] repl)) (by decide +kernel)
  · exact absurd (resolveBases_unique h tape 9 (O "o2") (t0 [])) (by decide +kernel)
  · exact absurd (resolveBases_unique h tape 9 (O "tuple:o2") (t0 [1])) (by decide +kernel)

theorem wrongWinner :
    -- always the conflict; the winner always kept; the questions the other way round; an exception of `issubclass` taken
    -- for a no; another message
    ¬WinnerIs (fun {_} _ _ _ => raise (.typeError conflictMsg)) ∧
    ¬WinnerIs (fun {_} _ w _ => pure w) ∧
    ¬WinnerIs (fun {_} W w b => do
      let m ← W.type b
      if ← W.subclass m w then return m
      if ← W.subclass w m then return w
      raise (.typeError conflictMsg)) ∧
    ¬WinnerIs (fun {_} W w b => tryE (winnerE W w b) (fun _ => true) (raise (.typeError conflictMsg))) ∧
    ¬WinnerIs (fun {_} W w b => tryE (winnerE W w b) (fun e => e = .typeError conflictMsg) (raise (.typeError "metaclass conflict"))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (winner_unique h tape (O "type:T2") (O "o3") (t0 [])) (by decide +kernel)
  · exact absurd (winner_unique h tape (O "type:T2") (O "o3") (t0 [])) (by decide +kernel)
  · exact absurd (winner_unique h tape (O "type:T2") (O "o3") (t0 [])) (by decide +kernel)
  · exact absurd (winner_unique h tape (O "type:T2") (O "o3") (t0 [1])) (by decide +kernel)
  · exact absurd (winner_unique h tape (O "type:T2") (O "o3") (t0 [2, 2])) (by decide +kernel)

theorem wrongCalculateMeta :
    -- always the conflict; `meta` itself; only the first base; the conflict instead of a second pass
    ¬CalculateMetaIs (fun {_} _ _ _ _ => raise (.typeError conflictMsg)) ∧
    ¬CalculateMetaIs (fun {_} _ _ m _ => pure m) ∧
    ¬CalculateMetaIs (fun {_} W n m bs => do
      match ← nextE W (← startE W bs) with
      | none => return m
      | some (b, _) => if n = 0 then raise .modelFuel else winnerE W m b) ∧
    ¬CalculateMetaIs (fun {_} W n m bs => if n = 9 then tryE (calculateMeta W 2 m bs) (fun _ => true) (raise (.typeError conflictMsg))
      else calculateMeta W n m bs) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (calculateMeta_unique h tape 9 (O "type:T2") (O "tuple:o3") (t0 [])) (by decide +kernel)
  · exact absurd (calculateMeta_unique h tape 9 (O "type:T2") (O "tuple:o3") (t0 [])) (by decide +kernel)
  · exact absurd (calculateMeta_unique h tape 9 (O "type:T2") (O "tuple:o3,o4") (t0 [])) (by decide +kernel)
  · exact absurd (calculateMeta_unique h tape 9 (O "type:T2") (O "tuple:o3,o4") (t0 [])) (by decide +kernel)

/-- `prepareClass` with another choice of the metaclass. -/
def prepareWith (W : TWorld σ) (name bases kwds : Ref) (choose : List (String × Ref) → EM σ Ref) :
    EM σ (Ref × Ref × List (String × Ref)) := do
  let kw ← if kwds = W.none then pure [] else W.dictOf kwds
  let mcs ← choose kw
  prepareTail W name bases (kw.filter fun p => p.1 ≠ "metaclass") mcs

theorem wrongPrepareClass :
    -- `_calculate_meta` skipped; `type` as the default with bases; the `metaclass` item kept in the keywords; a metaclass
    -- without `__prepare__` refused; an exception of `__prepare__` swallowed
    ¬PrepareClassIs (fun {_} W _ nm bs kwds => prepareWith W nm bs kwds (candidateE W bs)) ∧
    ¬PrepareClassIs (fun {_} W n nm bs kwds => prepareWith W nm bs kwds fun kw => do
      let m := (kw.lookup "metaclass").getD (W.glob "type")
      if ← W.isinst m .cls then calculateMeta W n m bs else pure m) ∧
    ¬PrepareClassIs (fun {_} W n nm bs kwds => do
      let r ← prepareClass W n nm bs kwds
      pure (r.1, r.2.1, ("metaclass", r.1) :: r.2.2)) ∧
    ¬PrepareClassIs (fun {_} W n nm bs kwds => do
      let r ← prepareClass W n nm bs kwds
      let _ ← W.getattr r.1 "__prepare__"
      pure r) ∧
    ¬PrepareClassIs (fun {_} W n nm bs kwds => tryE (prepareClass W n nm bs kwds) (fun _ => true) (do
      let ns ← W.make .dict
      pure (W.glob "type", ns, []))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (prepareClass_unique h tape 9 (O "str:N") (O "tuple:o3") (O "None") (t0 [])) (by decide +kernel)
  · exact absurd (prepareClass_unique h tape 9 (O "str:N") (O "tuple:o3") (O "None") (t0 [])) (by decide +kernel)
  · exact absurd (prepareClass_unique h tape 9 (O "str:N") (O "tuple:") (O "dict:metaclass=o2") (t0 [])) (by decide +kernel)
  · exact absurd (prepareClass_unique h tape 9 (O "str:N") (O "tuple:") (O "dict:metaclass=o2") (t0 [0, 2])) (by decide +kernel)
  · exact absurd (prepareClass_unique h tape 9 (O "str:N") (O "tuple:") (O "dict:metaclass=o2") (t0 [0, 0, 0, 1])) (by decide +kernel)

/-- `newClass` after `resolve_bases` and `prepare_class`. -/
def newWith (W : TWorld σ) (n : Nat) (nm bs kwds : Ref)
    (rest : Ref → Ref × Ref × List (String × Ref) → EM σ Ref) : EM σ Ref := do
  let rb ← resolveBases W n bs
  let p ← prepareClass W n nm rb kwds
  rest rb p

theorem wrongNewClass :
    -- `exec_body` left out; an exception of it swallowed; the metaclass called after a failing body; `__orig_bases__` always
    -- stored; never stored; the caller's bases given to the metaclass; the keywords left out
    ¬NewClassIs (fun {_} W n nm bs kwds _ => newClass W n nm bs kwds W.none) ∧
    ¬NewClassIs (fun {_} W n nm bs kwds b => newWith W n nm bs kwds fun rb p => do
      if b ≠ W.none then tryE (do let _ ← W.call b [p.2.1] []) (fun _ => true) (pure ())
      if rb ≠ bs then W.setitem p.2.1 (W.str "__orig_bases__") bs
      W.call p.1 [nm, rb, p.2.1] p.2.2) ∧
    ¬NewClassIs (fun {_} W n nm bs kwds b => newWith W n nm bs kwds fun rb p => do
      if b ≠ W.none then let _ ← W.call b [p.2.1] []
      W.setitem p.2.1 (W.str "__orig_bases__") bs
      W.call p.1 [nm, rb, p.2.1] p.2.2) ∧
    ¬NewClassIs (fun {_} W n nm bs kwds b => newWith W n nm bs kwds fun rb p => do
      if b ≠ W.none then let _ ← W.call b [p.2.1] []
      W.call p.1 [nm, rb, p.2.1] p.2.2) ∧
    ¬NewClassIs (fun {_} W n nm bs kwds b => newWith W n nm bs kwds fun rb p => do
      if b ≠ W.none then let _ ← W.call b [p.2.1] []
      if rb ≠ bs then W.setitem p.2.1 (W.str "__orig_bases__") bs
      W.call p.1 [nm, bs, p.2.1] p.2.2) ∧
    ¬NewClassIs (fun {_} W n nm bs kwds b => newWith W n nm bs kwds fun rb p => do
      if b ≠ W.none then let _ ← W.call b [p.2.1] []
      if rb ≠ bs then W.setitem p.2.1 (W.str "__orig_bases__") bs
      W.call p.1 [nm, rb, p.2.1] []) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (newClass_unique h tape 9 (O "str:N") (O "tuple:") (O "dict:metaclass=o2") (O "o4") (t0 [])) (by decide +kernel)
  · exact absurd (newClass_unique h tape 9 (O "str:N") (O "tuple:") (O "dict:metaclass=o2") (O "o4") (t0 [0, 0, 0, 0, 1])) (by decide +kernel)
  · exact absurd (newClass_unique h tape 9 (O "str:N") (O "o4") (O "dict:metaclass=o2") (O "None") (t0 [])) (by decide +kernel)
  · exact absurd (newClass_unique h tape 9 (O "str:N") (O "tuple:o2") (O "dict:metaclass=o0") (O "None") (t0 [] repl)) (by decide +kernel)
  · exact absurd (newClass_unique h tape 9 (O "str:N") (O "tuple:o2") (O "dict:metaclass=o0") (O "None") (t0 [] repl)) (by decide +kernel)
  · exact absurd (newClass_unique h tape 9 (O "str:N") (O "tuple:") (O "dict:metaclass=o2,a=o3") (O "None") (t0 [])) (by decide +kernel)

theorem wrongGetOriginalBases :
    -- the name in plain quotes; a `ValueError` caught too; `__bases__` not read; `__bases__` as the result
    ¬GetOriginalBasesIs (fun {_} W c => tryE (do
      let d ← W.getattr c "__dict__"
      let g ← W.getattr d "get"
      let b ← W.getattr c "__bases__"
      W.call g [W.str "__orig_bases__", b] []) W.isAttr (do
        let n ← W.format (← W.getattr (← W.type c) "__name__")
        raise (.typeError ("Expected an instance of type, not '" ++ n ++ "'")))) ∧
    ¬GetOriginalBasesIs (fun {_} W c => tryE (getOriginalBases W c) (fun e => e.className = "ValueError")
      (raise (.typeError "Expected an instance of type, not 'T'"))) ∧
    ¬GetOriginalBasesIs (fun {_} W c => do
      let d ← W.getattr c "__dict__"
      let g ← W.getattr d "get"
      W.call g [W.str "__orig_bases__", W.none] []) ∧
    ¬GetOriginalBasesIs (fun {_} W c => do
      let b ← W.getattr c "__bases__"
      let _ ← getOriginalBases W c
      pure b) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (getOriginalBases_unique h tape (O "o2") (t0 [2])) (by decide +kernel)
  · exact absurd (getOriginalBases_unique h tape (O "o2") (t0 [1])) (by decide +kernel)
  · exact absurd (getOriginalBases_unique h tape (O "o2") (t0 [])) (by decide +kernel)
  · exact absurd (getOriginalBases_unique h tape (O "o2") (t0 [])) (by decide +kernel)

/-- The texts for names that `repr` does not put into plain quotes, as CPython 3.15.2 gives them. -/
theorem originalBases_quotes :
    (getOriginalBases tape (O "o2") (t0 [2])).1 = .error (.typeError "Expected an instance of type, not \"it's\"") ∧
    (getOriginalBases tape (O "o3") (t0 [2])).1 = .error (.typeError "Expected an instance of type, not 'a\"\\'\\\\\\n'") := by
  decide +kernel

/-- `dcaInit` with another doc and other values of the two flags. -/
def initWith (W : TWorld σ) (self g fs fd : Ref) (doc : EM σ Ref) (ow : Bool) (abs : EM σ Bool) : EM σ Unit := do
  W.setattr self "fget" g
  W.setattr self "fset" fs
  W.setattr self "fdel" fd
  let d ← doc
  W.setattr self "__doc__" d
  W.setattr self "overwrite_doc" (W.bool ow)
  let b ← abs
  W.setattr self "__isabstractmethod__" (W.bool b)

theorem wrongDcaInit :
    -- `overwrite_doc = not doc`; the doc of `fget` always; `__isabstractmethod__` always false; an exception swallowed;
    -- no `fget` stored
    ¬DcaInitIs (fun {_} W a g s d doc => do
      let t ← W.truth doc
      initWith W a g s d (if t then pure doc else W.getattr g "__doc__") (!t) (do
        W.truth (← getattrD W.toEWorld g "__isabstractmethod__" (W.bool false)))) ∧
    ¬DcaInitIs (fun {_} W a g s d doc => initWith W a g s d (W.getattr g "__doc__") (decide (doc = W.none)) (do
      W.truth (← getattrD W.toEWorld g "__isabstractmethod__" (W.bool false)))) ∧
    ¬DcaInitIs (fun {_} W a g s d doc => initWith W a g s d (do if ← W.truth doc then pure doc else W.getattr g "__doc__")
      (decide (doc = W.none)) (pure false)) ∧
    ¬DcaInitIs (fun {_} W a g s d doc => tryE (dcaInit W a g s d doc) (fun _ => true) (pure ())) ∧
    ¬DcaInitIs (fun {_} W a _ s d doc => dcaInit W a W.none s d doc) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (dcaInit_unique h tape (O "o2") (O "o3") (O "None") (O "None") (O "str:") (t0 [])) (by decide +kernel)
  · exact absurd (dcaInit_unique h tape (O "o2") (O "o3") (O "None") (O "None") (O "str:D") (t0 [])) (by decide +kernel)
  · exact absurd (dcaInit_unique h tape (O "o2") (O "o3") (O "None") (O "None") (O "str:D") (t0 [])) (by decide +kernel)
  · exact absurd (dcaInit_unique h tape (O "o2") (O "o3") (O "None") (O "None") (O "None") (t0 [0, 0, 0, 1])) (by decide +kernel)
  · exact absurd (dcaInit_unique h tape (O "o2") (O "o3") (O "None") (O "None") (O "str:D") (t0 [])) (by decide +kernel)

theorem wrongDcaGet :
    -- a `ValueError` through the class; a message there; an exception of `fget` turned into "unreadable attribute"; `None`
    -- returned
    ¬DcaGetIs (fun {_} W a i => if i = W.none then tryE (dcaGet W a i) (fun _ => true) (raise (.valueError "")) else dcaGet W a i) ∧
    ¬DcaGetIs (fun {_} W a i => tryE (dcaGet W a i) (fun e => e = attrErr "") (raise (attrErr "unreadable attribute"))) ∧
    ¬DcaGetIs (fun {_} W a i => tryE (dcaGet W a i) (fun _ => i ≠ W.none) (raise (attrErr "unreadable attribute"))) ∧
    ¬DcaGetIs (fun {_} W a i => do let _ ← dcaGet W a i; pure W.none) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (dcaGet_unique h tape (O "o2") (O "None") (t0 [0, 2])) (by decide +kernel)
  · exact absurd (dcaGet_unique h tape (O "o2") (O "None") (t0 [0, 2])) (by decide +kernel)
  · exact absurd (dcaGet_unique h tape (O "o2") (O "o3") (t0 [0, 0, 1])) (by decide +kernel)
  · exact absurd (dcaGet_unique h tape (O "o2") (O "o3") (t0 [])) (by decide +kernel)

theorem wrongDcaSet :
    -- never calls `fset`; the arguments swapped; an exception swallowed; always "can't set attribute"
    ¬DcaSetIs (fun {_} W a _ _ => do let _ ← W.getattr a "fset"; let _ ← W.getattr a "fset") ∧
    ¬DcaSetIs (fun {_} W a i v => dcaSet W a v i) ∧
    ¬DcaSetIs (fun {_} W a i v => tryE (dcaSet W a i v) (fun _ => true) (pure ())) ∧
    ¬DcaSetIs (fun {_} _ _ _ _ => raise (attrErr "can't set attribute")) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (dcaSet_unique h tape (O "o2") (O "o3") (O "o4") (t0 [])) (by decide +kernel)
  · exact absurd (dcaSet_unique h tape (O "o2") (O "o3") (O "o4") (t0 [])) (by decide +kernel)
  · exact absurd (dcaSet_unique h tape (O "o2") (O "o3") (O "o4") (t0 [0, 0, 1])) (by decide +kernel)
  · exact absurd (dcaSet_unique h tape (O "o2") (O "o3") (O "o4") (t0 [])) (by decide +kernel)

theorem wrongDcaDelete :
    -- never calls `fdel`; calls `fset`; an exception swallowed; always "can't delete attribute"
    ¬DcaDeleteIs (fun {_} W a _ => do let _ ← W.getattr a "fdel"; let _ ← W.getattr a "fdel") ∧
    ¬DcaDeleteIs (fun {_} W a i => do
      if (← W.getattr a "fset") = W.none then raise (attrErr "can't delete attribute")
      else do let f ← W.getattr a "fset"; let _ ← W.call f [i] []) ∧
    ¬DcaDeleteIs (fun {_} W a i => tryE (dcaDelete W a i) (fun _ => true) (pure ())) ∧
    ¬DcaDeleteIs (fun {_} _ _ _ => raise (attrErr "can't delete attribute")) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (dcaDelete_unique h tape (O "o2") (O "o3") (t0 [])) (by decide +kernel)
  · exact absurd (dcaDelete_unique h tape (O "o2") (O "o3") (t0 [])) (by decide +kernel)
  · exact absurd (dcaDelete_unique h tape (O "o2") (O "o3") (t0 [0, 0, 1])) (by decide +kernel)
  · exact absurd (dcaDelete_unique h tape (O "o2") (O "o3") (t0 [])) (by decide +kernel)

theorem wrongDcaGetter :
    -- the old doc always kept; the class itself instead of `type(self)`; `overwrite_doc` not copied; `self` changed and
    -- returned
    ¬DcaGetterIs (fun {_} W a g => do
      let _ ← W.truth (← W.getattr a "overwrite_doc")
      let r ← W.call (← W.type a) [g, ← W.getattr a "fset", ← W.getattr a "fdel", ← W.getattr a "__doc__"] []
      copyOverwrite W a r) ∧
    ¬DcaGetterIs (fun {_} W a g => do
      let ow ← W.truth (← W.getattr a "overwrite_doc")
      let fdoc ← if ow then W.getattr g "__doc__" else pure W.none
      let fs ← W.getattr a "fset"
      let fd ← W.getattr a "fdel"
      let d ← if ← W.truth fdoc then pure fdoc else W.getattr a "__doc__"
      let r ← W.call (W.glob "DynamicClassAttribute") [g, fs, fd, d] []
      copyOverwrite W a r) ∧
    ¬DcaGetterIs (fun {_} W a g => do
      let ow ← W.truth (← W.getattr a "overwrite_doc")
      let fdoc ← if ow then W.getattr g "__doc__" else pure W.none
      let fs ← W.getattr a "fset"
      let fd ← W.getattr a "fdel"
      let d ← if ← W.truth fdoc then pure fdoc else W.getattr a "__doc__"
      W.call (← W.type a) [g, fs, fd, d] []) ∧
    ¬DcaGetterIs (fun {_} W a g => do W.setattr a "fget" g; pure a) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (dcaGetter_unique h tape (O "o2") (O "o3") (t0 [])) (by decide +kernel)
  · exact absurd (dcaGetter_unique h tape (O "o2") (O "o3") (t0 [])) (by decide +kernel)
  · exact absurd (dcaGetter_unique h tape (O "o2") (O "o3") (t0 [])) (by decide +kernel)
  · exact absurd (dcaGetter_unique h tape (O "o2") (O "o3") (t0 [])) (by decide +kernel)

theorem wrongDcaSetter :
    -- the doc lost; the doc of `fset`; `fget` lost, and `__isabstractmethod__` with it; `self` changed and returned
    ¬DcaSetterIs (fun {_} W a g => do
      let r ← W.call (← W.type a) [← W.getattr a "fget", g, ← W.getattr a "fdel", W.none] []
      copyOverwrite W a r) ∧
    ¬DcaSetterIs (fun {_} W a g => do
      let r ← W.call (← W.type a) [← W.getattr a "fget", g, ← W.getattr a "fdel", ← W.getattr g "__doc__"] []
      copyOverwrite W a r) ∧
    ¬DcaSetterIs (fun {_} W a g => do
      let r ← W.call (← W.type a) [W.none, g, ← W.getattr a "fdel", ← W.getattr a "__doc__"] []
      copyOverwrite W a r) ∧
    ¬DcaSetterIs (fun {_} W a g => do W.setattr a "fset" g; pure a) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals exact absurd (dcaSetter_unique h tape (O "o2") (O "o3") (t0 [])) (by decide +kernel)

theorem wrongDcaDeleter :
    -- the doc lost; the doc of `fdel`; the new function stored as `fset`; `self` changed and returned
    ¬DcaDeleterIs (fun {_} W a g => do
      let r ← W.call (← W.type a) [← W.getattr a "fget", ← W.getattr a "fset", g, W.none] []
      copyOverwrite W a r) ∧
    ¬DcaDeleterIs (fun {_} W a g => do
      let r ← W.call (← W.type a) [← W.getattr a "fget", ← W.getattr a "fset", g, ← W.getattr g "__doc__"] []
      copyOverwrite W a r) ∧
    ¬DcaDeleterIs (fun {_} W a g => dcaSetter W a g) ∧
    ¬DcaDeleterIs (fun {_} W a g => do W.setattr a "fdel" g; pure a) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals exact absurd (dcaDeleter_unique h tape (O "o2") (O "o3") (t0 [])) (by decide +kernel)

theorem wrongWrapperInit :
    -- never a native generator; the names swapped; `None` for both names; an exception swallowed
    ¬WrapperInitIs (fun {_} W g => do let w ← wrapperInit W g; pure { w with isgen := false }) ∧
    ¬WrapperInitIs (fun {_} W g => do let w ← wrapperInit W g; pure { w with name := w.qualname, qualname := w.name }) ∧
    ¬WrapperInitIs (fun {_} W g => do let w ← wrapperInit W g; pure { w with name := W.none, qualname := W.none }) ∧
    ¬WrapperInitIs (fun {_} W g => tryE (wrapperInit W g) (fun _ => true) (pure ⟨g, false, W.none, W.none⟩)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (wrapperInit_unique h tape (O "gen:35") (t0 [])) (by decide +kernel)
  · exact absurd (wrapperInit_unique h tape (O "o2") (t0 [] [("__name__", ["o3"])])) (by decide +kernel)
  · exact absurd (wrapperInit_unique h tape (O "o2") (t0 [])) (by decide +kernel)
  · exact absurd (wrapperInit_unique h tape (O "o2") (t0 [1])) (by decide +kernel)

theorem wrongWrapperIter :
    -- always the wrapper; always the generator; the two the other way round
    ¬WrapperIterIs (fun self _ => self) ∧ ¬WrapperIterIs (fun _ w => w.wrapped) ∧
    ¬WrapperIterIs (fun self w => if w.isgen then self else w.wrapped) := by
  have g : ∀ f, WrapperIterIs f → f 0 ⟨O "gen:35", true, O "str:g", O "str:g"⟩ = O "gen:35" := fun f h =>
    (h TS tape 0 (O "gen:35") (t0 []) (t0 []) (t0 []) (O "glob:GeneratorType") _ (by decide +kernel) (by decide +kernel)).1
      (by decide +kernel)
  have n : ∀ f, WrapperIterIs f → f 0 ⟨O "abcgen", false, O "None", O "None"⟩ = 0 := fun f h =>
    (h TS tape 0 (O "abcgen") (t0 []) (t0 []) (t0 []) (O "glob:X") _ (by decide +kernel) (by decide +kernel)).2 (by decide +kernel)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (g _ h) (by decide +kernel)
  · exact absurd (n _ h) (by decide +kernel)
  · exact absurd (g _ h) (by decide +kernel)

theorem wrongCrState :
    -- `gi_state` unchanged; `None` for a state that is no `str`; only the first `GEN_`; an exception swallowed
    ¬CrStateIs (fun {_} W w => do let _ ← crState W w; W.getattr w.wrapped "gi_state") ∧
    ¬CrStateIs (fun {_} W w => tryE (crState W w) W.isAttr (pure W.none)) ∧
    ¬CrStateIs (fun {_} W w => do
      let st ← W.getattr w.wrapped "gi_state"
      let m ← W.getattr st "replace"
      W.call m [W.str "GEN_", W.str "CORO_", W.int 1] []) ∧
    ¬CrStateIs (fun {_} W w => tryE (crState W w) (fun _ => true) (pure (W.str "CORO_CLOSED"))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (crState_unique h tape ⟨O "o2", false, 0, 0⟩ (t0 [] [("gi_state", ["str:GEN_CLOSED"])])) (by decide +kernel)
  · exact absurd (crState_unique h tape ⟨O "o2", false, 0, 0⟩ (t0 [] [("gi_state", ["int:5"])])) (by decide +kernel)
  · exact absurd (crState_unique h tape ⟨O "o2", false, 0, 0⟩ (t0 [] [("gi_state", ["o3"])])) (by decide +kernel)
  · exact absurd (crState_unique h tape ⟨O "o2", false, 0, 0⟩ (t0 [1])) (by decide +kernel)

theorem wrongCoroutine :
    -- a plain function given back unwrapped; refused; the generator function given back without the new flag; the code
    -- replaced also for a coroutine function; an exception swallowed
    ¬CoroutineIs (fun {_} W f => do let _ ← coroutine W f; pure f) ∧
    ¬CoroutineIs (fun {_} W f => do
      let r ← coroutine W f
      if r = f then pure f else raise (.typeError "types.coroutine() expects a callable")) ∧
    ¬CoroutineIs (fun {_} W f => do
      if !(← W.isCallable f) then raise (.typeError "types.coroutine() expects a callable")
      else if (← W.getattr f "__class__") = W.glob "FunctionType" then return f
      else wrapFunc W f) ∧
    ¬CoroutineIs (fun {_} W f => do
      let r ← coroutine W f
      if r = f then
        let co ← W.getattr f "__code__"
        W.setattr f "__code__" co
      pure r) ∧
    ¬CoroutineIs (fun {_} W f => tryE (coroutine W f) (fun _ => true) (pure f)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (coroutine_unique h tape (O "fn:3") (t0 [])) (by decide +kernel)
  · exact absurd (coroutine_unique h tape (O "fn:3") (t0 [])) (by decide +kernel)
  · exact absurd (coroutine_unique h tape (O "fn:35") (t0 [])) (by decide +kernel)
  · exact absurd (coroutine_unique h tape (O "fn:131") (t0 [])) (by decide +kernel)
  · exact absurd (coroutine_unique h tape (O "o2") (t0 [1])) (by decide +kernel)

theorem wrongWrappedCall :
    -- the arguments dropped; `None` instead of the result; every generator wrapped; an exception swallowed
    ¬WrappedCallIs (fun {_} W f _ _ => wrappedCall W f [] []) ∧
    ¬WrappedCallIs (fun {_} W f a k => do
      match ← wrappedCall W f a k with
      | .obj _ => pure (.obj W.none)
      | w => pure w) ∧
    ¬WrappedCallIs (fun {_} W f a k => do
      let c ← W.call f a k
      if ← W.isAbc c .generator then pure (.wrapper (← wrapperInit W c)) else pure (.obj c)) ∧
    ¬WrappedCallIs (fun {_} W f a k => tryE (wrappedCall W f a k) (fun _ => true) (pure (.obj W.none))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (wrappedCall_unique h tape (O "o2") [O "o3"] [] (t0 [])) (by decide +kernel)
  · exact absurd (wrappedCall_unique h tape (O "o2") [O "o3"] [] (t0 [])) (by decide +kernel)
  · exact absurd (wrappedCall_unique h tape (O "o2") [] [] (t0 [] [("call", ["gen:291"])])) (by decide +kernel)
  · exact absurd (wrappedCall_unique h tape (O "o2") [] [] (t0 [1])) (by decide +kernel)

end

/-! ### The reads of `_GeneratorWrapper` -/

/-- An object whose every operation adds one to a counter and gives it. -/
def counter : GenObj Nat Nat :=
  let f : Nat → Nat × Py Nat := fun g => (g + 1, .ok g)
  { send := fun g _ => f g, throw := fun g _ _ => f g, close := f, next := f, giCode := f, giFrame := f, giRunning := f
    giYieldfrom := f, giSuspended := f, giState := f }

/-- The six properties. -/
def isRead {V : Type} : GenOp V → Bool
  | .giCode | .giFrame | .giRunning | .giYieldfrom | .giSuspended | .giState => true
  | _ => false

/-- For each of the six properties `p`, a wrapper is rejected in which only `p` is wrong, by reading the attribute twice,
by raising instead of the read, or by swallowing the exception and the effect of the read. -/
theorem wrongReads (p : GenOp Nat) (hp : isRead p = true) (f : {G V : Type} → GenObj G V → GenOp V → Wrapper G → Wrapper G × Py V)
    (hf : f counter p ⟨0⟩ = (p.wrapped counter (p.wrapped counter ⟨0⟩).1) ∨ f counter p ⟨0⟩ = (⟨0⟩, .error (attrErr "x")) ∨
      f counter p ⟨0⟩ = (⟨0⟩, .ok 0)) : ¬TransparentIs f := by
  intro h
  have e := transparent_unique h counter p ⟨0⟩
  have key : (f counter p ⟨0⟩).1.wrapped = 1 ∧ (f counter p ⟨0⟩).2 = .ok 0 := by
    rw [e]; cases p <;> first | exact ⟨rfl, rfl⟩ | exact absurd hp (by decide)
  rcases hf with hf | hf | hf <;> rw [hf] at key
  · have h2 : (2 : Nat) = 1 := by cases p <;> exact key.1
    exact absurd h2 (by decide)
  · exact absurd key.1 (by decide)
  · exact absurd key.1 (by decide)

end PyLean.CoreLibs.Misc.Types.Eff.TTape
