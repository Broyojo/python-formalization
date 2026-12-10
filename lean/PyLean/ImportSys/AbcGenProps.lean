import PyLean.ImportSys.AbcGen
import PyLean.ImportSys.ExtLoad

/-!
Properties of `ImportSys/AbcGen.lean`. Each statement's clauses enumerate the branches and
raising points of the body it covers, in source order.
-/

namespace PyLean.ImportSys.AbcGen

open PyLean.ImportSys

/-- `ImportError()`, what the default `get_source` / `get_filename` raise (`abc.py:139`,
`:170`). -/
def impErr0 : Exc := Exc.importError ""

/-- `InspectLoader.get_code`, `ExecutionLoader.get_code`, `source_to_code` and the default
`get_source` / `get_filename` (`abc.py:119-185`).
Branches: get_source raises (propagates) / returns None (None) / returns a source; then
(Execution) get_filename returns a path / raises ImportError (path '<string>') / raises
anything else (propagates); then self.source_to_code(source, path, fullname), its result or
exception returned. The default get_source raises ImportError(), so both get_code raise it;
the default get_filename's ImportError gives '<string>'; the default source_to_code is
compile(source, path, 'exec', dont_inherit=True, module=fullname), and with no path/fullname
compile(data, '<string>', 'exec', dont_inherit=True, module=None). -/
def AbcGetCodeRules : Prop :=
  ∀ (α N C : Type) (getSource : N → PyE (Option α)) (getFilename : N → PyE String)
    (s2c : α → String → N → PyE C) (compile : CompileArgs α → PyE C) (fullname : N),
    (getSource fullname = .ok none →
      inspGetCode getSource s2c fullname = .ok none ∧
      execGetCode getSource getFilename s2c fullname = .ok none) ∧
    (∀ e, getSource fullname = .error e →
      inspGetCode getSource s2c fullname = .error e ∧
      execGetCode getSource getFilename s2c fullname = .error e) ∧
    (∀ source, getSource fullname = .ok (some source) →
      inspGetCode getSource s2c fullname = some <$> s2c source "<string>" fullname ∧
      (∀ p, getFilename fullname = .ok p →
        execGetCode getSource getFilename s2c fullname = some <$> s2c source p fullname) ∧
      (∀ e, getFilename fullname = .error e → isImportErr e = true →
        execGetCode getSource getFilename s2c fullname = some <$> s2c source "<string>" fullname) ∧
      (∀ e, getFilename fullname = .error e → isImportErr e = false →
        execGetCode getSource getFilename s2c fullname = .error e) ∧
      execGetCode getSource (fun _ => .error impErr0) s2c fullname =
        some <$> s2c source "<string>" fullname) ∧
    inspGetCode (fun _ => (.error impErr0 : PyE (Option α))) s2c fullname = .error impErr0 ∧
    execGetCode (fun _ => (.error impErr0 : PyE (Option α))) getFilename s2c fullname =
      .error impErr0 ∧
    (∀ (fn : α) (source : α),
      inspGetCode (fun _ => .ok (some source)) (fun d p f => sourceToCode compile d p (some f)) fn =
        some <$> compile ⟨source, "<string>", "exec", true, some fn⟩) ∧
    (∀ data : α, sourceToCode compile data =
      compile ⟨data, "<string>", "exec", true, none⟩)

theorem abcGetCodeRules_proven : AbcGetCodeRules := by
  intro α N C getSource getFilename s2c compile fullname
  refine ⟨fun h => ?_, fun e h => ?_, fun source h => ?_, rfl, rfl, fun fn source => rfl,
    fun _ => rfl⟩
  · simp [inspGetCode, execGetCode, h, bind, Except.bind, pure, Except.pure]
  · simp [inspGetCode, execGetCode, h, bind, Except.bind]
  refine ⟨?_, fun p hp => ?_, fun e he hi => ?_, fun e he hi => ?_, ?_⟩
  · simp [inspGetCode, h, bind, Except.bind]
  · simp [execGetCode, h, hp, bind, Except.bind, pure, Except.pure]
  · simp [execGetCode, h, he, hi, bind, Except.bind, pure, Except.pure]
  · simp [execGetCode, h, he, hi, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [execGetCode, h, impErr0, isImportErr, Exc.importError, bind, Except.bind, pure,
      Except.pure]

/-- `SourceLoader.path_mtime` / `path_stats` (`abc.py:220-239`).
path_mtime branches: warn raises (propagates, before any lookup) / self.path_stats lookup
raises / its __func__ raises / it is the default (OSError()) / second lookup raises / call
raises / ['mtime'] raises / int() raises / int() result. path_stats: lookup raises /
__func__ raises / default (OSError()) / second lookup raises / call raises /
{'mtime': value}. With neither overridden both raise OSError() (no mutual recursion). -/
def PathStatsRules : Prop :=
  ∀ (M F D V : Type) (warn : PyE Unit) (stats : Meth M F D) (mt : Meth M F V)
    (sub : D → String → PyE V) (toInt : V → PyE Int) (path : String),
    let r := pathMtime warn stats sub toInt path
    let q := pathStats mt path
    (∀ e, warn = .error e → r = .error e) ∧
    (warn = .ok () →
      (∀ e, stats.get = .error e → r = .error e) ∧
      ∀ m, stats.get = .ok m →
        (∀ e, stats.func m = .error e → r = .error e) ∧
        ∀ f, stats.func m = .ok f →
          (stats.isDefault f = true → r = .error osErr) ∧
          (stats.isDefault f = false →
            r = (do let m2 ← stats.get; let d ← stats.call m2 path; let v ← sub d "mtime";
                    toInt v))) ∧
    (∀ e, mt.get = .error e → q = .error e) ∧
    (∀ m, mt.get = .ok m →
      (∀ e, mt.func m = .error e → q = .error e) ∧
      ∀ f, mt.func m = .ok f →
        (mt.isDefault f = true → q = .error osErr) ∧
        (mt.isDefault f = false →
          (∀ e, mt.call m path = .error e → q = .error e) ∧
          (∀ v, mt.call m path = .ok v → q = .ok [("mtime", v)])))

theorem pathStatsRules_proven : PathStatsRules := by
  intro M F D V warn stats mt sub toInt path
  dsimp only
  refine ⟨fun e h => by simp [pathMtime, h, bind, Except.bind], fun hw => ⟨fun e h => ?_,
    fun m hm => ⟨fun e h => ?_, fun f hf => ⟨fun hd => ?_, fun hd => ?_⟩⟩⟩, fun e h => ?_,
    fun m hm => ⟨fun e h => ?_, fun f hf => ⟨fun hd => ?_, fun hd => ⟨fun e h => ?_,
      fun v h => ?_⟩⟩⟩⟩
  · simp [pathMtime, hw, h, bind, Except.bind, pure, Except.pure]
  · simp [pathMtime, hw, hm, h, bind, Except.bind, pure, Except.pure]
  · simp [pathMtime, hw, hm, hf, hd, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
  · simp [pathMtime, hw, hm, hf, hd, bind, Except.bind, pure, Except.pure]
  · simp [pathStats, h, bind, Except.bind]
  · simp [pathStats, hm, h, bind, Except.bind]
  · simp [pathStats, hm, hf, hd, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
  · simp [pathStats, hm, hf, hd, h, bind, Except.bind, pure, Except.pure]
  · simp [pathStats, hm, hf, hd, h, bind, Except.bind, pure, Except.pure]

/-- `ResourceLoader.get_data` default (`abc.py:91-95`: `raise OSError`) reaching its caller
`SourceLoader.get_source` (`_bootstrap_external.py`, `slGetSource`): with a filename, the
`OSError()` becomes `ImportError('source not available through get_data()', name=fullname)`. -/
def GetDataDefault : Prop :=
  ∀ (β : Type) (path : CachePath.UStr) (decode : Ext.Bytes → PyE β) (fullname : String),
    Ext.slGetSource (.ok path) (fun _ => .error osErr) decode fullname =
      .error (Exc.importError "source not available through get_data()" (some fullname))

theorem getDataDefault_proven : GetDataDefault := by
  intro β path decode fullname
  simp [Ext.slGetSource, osErr, Ext.isOSError, Ext.osErrorNames, bind, Except.bind, throw,
    throwThe, MonadExceptOf.throw]

/-- `_register(abstract_cls, *classes)`, `abc.py:25-33`, for one class `c` followed by the
rest. Branches: register(c) raises (stops, later classes untouched) / `_frozen_importlib is
None` (next class) / `c.__name__` raises / getattr(_frozen_importlib, name) succeeds /
raises AttributeError (then `c.__name__` again and getattr(_frozen_importlib_external, ...),
each raising out) / raises anything else (propagates) / register(frozen_cls) raises / next. -/
def RegisterRules : Prop :=
  ∀ (S C : Type) (R : RegOps S C) (c : C) (rest : List C) (s : S),
    let r := register R (c :: rest) s
    register R [] s = (s, .ok ()) ∧
    (∀ s1 e, R.reg c s = (s1, .error e) → r = (s1, .error e)) ∧
    ∀ s1, R.reg c s = (s1, .ok ()) →
      (R.frozenNone = true → r = register R rest s1) ∧
      (R.frozenNone = false →
        (∀ e, R.name c s1 = .error e → r = (s1, .error e)) ∧
        ∀ n, R.name c s1 = .ok n →
          (∀ f, R.getF n s1 = .ok f → r = match R.reg f s1 with
            | (s2, .error e) => (s2, .error e)
            | (s2, .ok ()) => register R rest s2) ∧
          (∀ e, R.getF n s1 = .error e → e.cls ≠ "AttributeError" → r = (s1, .error e)) ∧
          (∀ e, R.getF n s1 = .error e → e.cls = "AttributeError" →
            ∀ f, R.getE n s1 = .ok f → r = match R.reg f s1 with
              | (s2, .error e) => (s2, .error e)
              | (s2, .ok ()) => register R rest s2) ∧
          (∀ e, R.getF n s1 = .error e → e.cls = "AttributeError" →
            ∀ e2, R.getE n s1 = .error e2 → r = (s1, .error e2)))

theorem registerRules_proven : RegisterRules := by
  intro S C R c rest s
  dsimp only
  refine ⟨rfl, fun s1 e h => by simp [register, h], fun s1 h => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · simp [register, h, hf]
  refine ⟨fun e hn => by simp [register, h, hf, hn], fun n hn => ⟨fun f hg => ?_,
    fun e hg ha => ?_, fun e hg ha f he => ?_, fun e hg ha e2 he => ?_⟩⟩
  · simp only [register, h, hf, hn, hg, Bool.false_eq_true, if_false]
    generalize R.reg f s1 = x; rcases x with ⟨s2, _ | ⟨⟩⟩ <;> rfl
  · simp [register, h, hf, hn, hg, ha]
  · simp only [register, h, hf, hn, hg, ha, he, Bool.false_eq_true, if_false, if_true,
      beq_self_eq_true]
    generalize R.reg f s1 = x; rcases x with ⟨s2, _ | ⟨⟩⟩ <;> rfl
  · simp [register, h, hf, hn, hg, ha, he]

/-- `importlib.invalidate_caches()`, `__init__.py:63-68`, one iteration. Branches: next()
raises (propagates) / is exhausted (None returned) / gives a finder: hasattr raises
(propagates) / is false (next finder, no call) / is true: the call raises (propagates, later
finders not visited) / returns (next finder). -/
def InvalidateCachesRules : Prop :=
  ∀ (S F : Type) (I : InvOps S F) (n : Nat) (s : S),
    let r := invalidateCaches I (n + 1) s
    (∀ s1 e, I.next s = (s1, .error e) → r = (s1, .error e)) ∧
    (∀ s1, I.next s = (s1, .ok none) → r = (s1, .ok ())) ∧
    ∀ s1 f, I.next s = (s1, .ok (some f)) →
      (∀ s2 e, I.has f s1 = (s2, .error e) → r = (s2, .error e)) ∧
      (∀ s2, I.has f s1 = (s2, .ok false) → r = invalidateCaches I n s2) ∧
      (∀ s2, I.has f s1 = (s2, .ok true) →
        (∀ s3 e, I.inv f s2 = (s3, .error e) → r = (s3, .error e)) ∧
        (∀ s3, I.inv f s2 = (s3, .ok ()) → r = invalidateCaches I n s3))

theorem invalidateCachesRules_proven : InvalidateCachesRules := by
  intro S F I n s
  dsimp only
  refine ⟨fun s1 e h => by simp [invalidateCaches, h], fun s1 h => by simp [invalidateCaches, h],
    fun s1 f h => ⟨fun s2 e h2 => by simp [invalidateCaches, h, h2],
      fun s2 h2 => by simp [invalidateCaches, h, h2], fun s2 h2 => ⟨fun s3 e h3 => ?_,
      fun s3 h3 => ?_⟩⟩⟩
  · simp [invalidateCaches, h, h2, h3]
  · simp [invalidateCaches, h, h2, h3]

/-- `_incompatible_extension_module_restrictions` (`util.py:150-164`) with
`_imp._override_multi_interp_extensions_check` (`import.c:5398-5414`).
`__init__`: bool(disable_check) raising propagates, else stored with no `old`. `override`:
-1 when disable_check else 1. `__enter__`: main interpreter → RuntimeError('... cannot be used
in the main interpreter'), free-threaded → RuntimeError('... free-threaded build'), nothing
changed, no `old`; otherwise the interpreter's override becomes `override`, `old` its
previous value, and the result is `self` itself (`:155`, for every object `self` of any type, so
a body returning `None` or anything but `self` fails). `__exit__`: no `old` → AttributeError, nothing changed; else `old` is deleted
first, then the same refusals, else the override is restored to `old`. Round trip: in a
subinterpreter of a GIL build, enter then exit restores the interpreter's override and leaves
no `old`; a second exit raises AttributeError. -/
def IncompatRules : Prop :=
  ∀ (O : Type) (self : O) (truth : PyE Bool) (c : Ctx) (i : Interp),
    (∀ e, truth = .error e → ctxInit truth = .error e) ∧
    (∀ b, truth = .ok b → ctxInit truth = .ok { disableCheck := b, old := none }) ∧
    ctxOverride c = (if c.disableCheck then -1 else 1) ∧
    (i.isMain = true → ctxEnter self c i = ((c, i), .error (runtimeErr
      "_imp._override_multi_interp_extensions_check() cannot be used in the main interpreter"))) ∧
    (i.isMain = false → i.freeThreaded = true → ctxEnter self c i = ((c, i), .error (runtimeErr
      "_imp._override_multi_interp_extensions_check() cannot be used in the free-threaded build"))) ∧
    (i.isMain = false → i.freeThreaded = false →
      ctxEnter self c i = (({ c with old := some i.ovr }, { i with ovr := ctxOverride c }),
        .ok self)) ∧
    (c.old = none → ctxExit c i = ((c, i), .error noOldErr)) ∧
    (∀ old, c.old = some old →
      (i.isMain = true → (ctxExit c i).1.1.old = none ∧ (ctxExit c i).1.2 = i ∧
        (ctxExit c i).2.toBool = false) ∧
      (i.isMain = false → i.freeThreaded = true → (ctxExit c i).1.1.old = none ∧
        (ctxExit c i).1.2 = i ∧ (ctxExit c i).2.toBool = false) ∧
      (i.isMain = false → i.freeThreaded = false →
        ctxExit c i = (({ c with old := none }, { i with ovr := old }), .ok ()))) ∧
    (c.old = none → i.isMain = false → i.freeThreaded = false →
      let (ci, _) := ctxEnter self c i
      let (cj, _) := ctxExit ci.1 ci.2
      cj.2 = i ∧ cj.1.old = none ∧ (ctxExit cj.1 cj.2).2 = .error noOldErr)

theorem incompatRules_proven : IncompatRules := by
  intro O self truth c i
  refine ⟨fun e h => by simp [ctxInit, h, bind, Except.bind],
    fun b h => by simp [ctxInit, h, bind, Except.bind, pure, Except.pure], rfl,
    fun hm => by simp [ctxEnter, overrideCheck, hm],
    fun hm hf => by simp [ctxEnter, overrideCheck, hm, hf],
    fun hm hf => by simp [ctxEnter, overrideCheck, hm, hf],
    fun h => by simp [ctxExit, h], fun old h => ⟨fun hm => ?_, fun hm hf => ?_, fun hm hf => ?_⟩,
    fun h hm hf => ?_⟩
  · simp [ctxExit, h, overrideCheck, hm, Except.toBool]
  · simp [ctxExit, h, overrideCheck, hm, hf, Except.toBool]
  · simp [ctxExit, h, overrideCheck, hm, hf]
  · cases i
    simp_all [ctxEnter, ctxExit, overrideCheck]

end PyLean.ImportSys.AbcGen
