import PyLean.ImportSys.ExtGetCode

/-!
Properties of `SourceLoader.get_code` and `SourceLoader.source_to_code`
(`ImportSys/ExtGetCode.lean`).
-/

namespace PyLean.ImportSys.Ext

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-- `SourceLoader.get_code(fullname)`, `:814-897`, for every behaviour of the callbacks it runs.
Branches of the body, in source order, each with its clause:
* `self.get_filename(fullname)` (called with the `fullname` argument; every later clause takes
  its result for that argument, so a call with another name such as `self.name` fails them for
  some `E`) raises: propagates, nothing written (clause 1);
* `cache_from_source(source_path)` (`:827-830`) raises `NotImplementedError`: no pyc is read
  and nothing is written; the result is `source_to_code(get_data(source_path), ...)`, either
  exception propagating (clause 2); another exception propagates (clause 3);
* `self.path_stats(source_path)` (`:832-835`) raises an `OSError`: the source is compiled and
  nothing is written (no mtime) (clause 4); another exception propagates (clause 5);
* `int(st['mtime'])` (`:837`) raises: propagates (clause 6);
* `self.get_data(bytecode_path)` (`:838-841`) raises an `OSError`: the source path with a
  bytecode path and the mtime and the initial locals (clause 7); another exception propagates
  (clause 8);
* the `try` (`:845-870`) completes: `_compile_bytecode(memoryview(data)[16:], name=fullname,
  bytecode_path=bytecode_path, source_path=source_path)`, its exception propagating, nothing
  written (clause 9); it raises `ImportError` (a subclass included) or `EOFError`: the source path
  with the locals as the `try` left them (clause 10); another exception propagates, nothing
  written (clause 11).
The `try` (`slValidate`): `_classify_pyc`'s exception with the initial locals (clause 12); flags
without bit 0: `st['size']` then `_validate_timestamp_pyc(data, source_mtime, size)` (clause 13);
with bit 0, `hash_based` and `check_source = flags & 0b10 != 0` are set and, when
`check_hash_based_pycs` is `'never'`, or the source is unchecked and the mode is not `'always'`,
the pyc is accepted without reading the source (clause 14); otherwise `get_data(source_path)`'s
exception propagates out of the `try` (clause 15), the bytes are kept in `source_bytes`, then
`_imp.source_hash`'s exception (clause 16), else the hash is kept in `source_hash` and
`_validate_hash_pyc` decides (clause 17).
The source path (`slFromSource`, `:879-897`): `source_bytes` read by the `try` is reused, else
`get_data(source_path)`, whose exception propagates (clause 18); `source_to_code`'s exception
propagates (clause 19); with `sys.dont_write_bytecode`, no bytecode path or no mtime the code is
returned and nothing written (clause 20); otherwise the pyc data's exception propagates (clause
21), else `self._cache_bytecode(source_path, bytecode_path, data)` is called and its
`NotImplementedError` ignored, another exception propagating, the code returned otherwise
(clause 22). The data (`slPycData`, `:884-891`): a hash-based pyc with `check_source` and the
saved `source_hash` (clause 23) or, when none was computed, a fresh `_imp.source_hash` whose
exception propagates (clause 24); else a timestamp pyc with `source_mtime` and
`len(source_bytes)` (clause 25). -/
def GetCodeRules : Prop :=
  ∀ (E : SLEnv) (fn : String),
    (∀ e, E.getFilename fn = .error e → slGetCode E fn = (none, .error e)) ∧
    (∀ sp e, E.getFilename fn = .ok sp → E.cacheFromSource sp = .error e →
      e.cls = "NotImplementedError" →
      slGetCode E fn = (none, (E.getData sp >>= fun sb => (E.sourceToCode sb sp fn).map .src))) ∧
    (∀ sp e, E.getFilename fn = .ok sp → E.cacheFromSource sp = .error e →
      e.cls ≠ "NotImplementedError" → slGetCode E fn = (none, .error e)) ∧
    (∀ sp bp e, E.getFilename fn = .ok sp → E.cacheFromSource sp = .ok bp →
      E.pathStats sp = .error e → isOSError e = true →
      slGetCode E fn = (none, (E.getData sp >>= fun sb => (E.sourceToCode sb sp fn).map .src))) ∧
    (∀ sp bp e, E.getFilename fn = .ok sp → E.cacheFromSource sp = .ok bp →
      E.pathStats sp = .error e → isOSError e = false → slGetCode E fn = (none, .error e)) ∧
    (∀ sp bp st e, E.getFilename fn = .ok sp → E.cacheFromSource sp = .ok bp →
      E.pathStats sp = .ok st → st.mtime = .error e → slGetCode E fn = (none, .error e)) ∧
    (∀ sp bp st mt e, E.getFilename fn = .ok sp → E.cacheFromSource sp = .ok bp →
      E.pathStats sp = .ok st → st.mtime = .ok mt → E.getData bp = .error e →
      isOSError e = true → slGetCode E fn = slFromSource E fn sp (some bp) (some mt) {}) ∧
    (∀ sp bp st mt e, E.getFilename fn = .ok sp → E.cacheFromSource sp = .ok bp →
      E.pathStats sp = .ok st → st.mtime = .ok mt → E.getData bp = .error e →
      isOSError e = false → slGetCode E fn = (none, .error e)) ∧
    (∀ sp bp st mt data s, E.getFilename fn = .ok sp → E.cacheFromSource sp = .ok bp →
      E.pathStats sp = .ok st → st.mtime = .ok mt → E.getData bp = .ok data →
      slValidate E fn sp mt st data = (s, .ok ()) →
      slGetCode E fn = (none, (Pyc.compileBytecode (E.loads (data.drop 16)) (some fn) (some bp)
        (some sp)).map .pyc)) ∧
    (∀ sp bp st mt data s e, E.getFilename fn = .ok sp → E.cacheFromSource sp = .ok bp →
      E.pathStats sp = .ok st → st.mtime = .ok mt → E.getData bp = .ok data →
      slValidate E fn sp mt st data = (s, .error e) → isImpOrEof e = true →
      slGetCode E fn = slFromSource E fn sp (some bp) (some mt) s) ∧
    (∀ sp bp st mt data s e, E.getFilename fn = .ok sp → E.cacheFromSource sp = .ok bp →
      E.pathStats sp = .ok st → st.mtime = .ok mt → E.getData bp = .ok data →
      slValidate E fn sp mt st data = (s, .error e) → isImpOrEof e = false →
      slGetCode E fn = (none, .error e)) ∧
    -- the `try`
    (∀ sp mt st data e, Pyc.classifyPyc data fn (some fn) = .error e →
      slValidate E fn sp mt st data = ({}, .error e)) ∧
    (∀ sp mt st data flags, Pyc.classifyPyc data fn (some fn) = .ok flags → flags % 2 = 0 →
      slValidate E fn sp mt st data = ({}, st.size >>= fun sz =>
        Pyc.validateTimestampPyc data (.int mt) (some sz) fn (some fn))) ∧
    (∀ sp mt st data flags, Pyc.classifyPyc data fn (some fn) = .ok flags → flags % 2 = 1 →
      (E.checkHash = "never" ∨ ((flags / 2) % 2 = 0 ∧ E.checkHash ≠ "always")) →
      slValidate E fn sp mt st data =
        ({ hashBased := true, checkSource := (flags / 2) % 2 != 0 }, .ok ())) ∧
    (∀ sp mt st data flags, Pyc.classifyPyc data fn (some fn) = .ok flags → flags % 2 = 1 →
      E.checkHash ≠ "never" → ((flags / 2) % 2 = 1 ∨ E.checkHash = "always") →
      (∀ e, E.getData sp = .error e → slValidate E fn sp mt st data =
        ({ hashBased := true, checkSource := (flags / 2) % 2 != 0 }, .error e)) ∧
      (∀ sb e, E.getData sp = .ok sb → E.sourceHash sb = .error e →
        slValidate E fn sp mt st data =
          (GCState.mk (some sb) none true ((flags / 2) % 2 != 0), .error e)) ∧
      (∀ sb h, E.getData sp = .ok sb → E.sourceHash sb = .ok h →
        slValidate E fn sp mt st data = (GCState.mk (some sb) (some h) true ((flags / 2) % 2 != 0),
          Pyc.validateHashPyc data h fn (some fn)))) ∧
    -- the source path
    (∀ sp bp mt s,
      (∀ b, s.sourceBytes = some b →
        slFromSource E fn sp bp mt s = slFromSource { E with getData := fun _ => .ok b } fn sp bp mt s) ∧
      (∀ e, s.sourceBytes = none → E.getData sp = .error e → slFromSource E fn sp bp mt s = (none, .error e))) ∧
    (∀ sp bp mt s sb e, (s.sourceBytes = some sb ∨ (s.sourceBytes = none ∧ E.getData sp = .ok sb)) →
      E.sourceToCode sb sp fn = .error e → slFromSource E fn sp bp mt s = (none, .error e)) ∧
    (∀ sp bp mt s sb code, (s.sourceBytes = some sb ∨ (s.sourceBytes = none ∧ E.getData sp = .ok sb)) →
      E.sourceToCode sb sp fn = .ok code → (E.dontWrite = true ∨ bp = none ∨ mt = none) →
      slFromSource E fn sp bp mt s = (none, .ok (.src code))) ∧
    (∀ sp bp mt s sb code e, (s.sourceBytes = some sb ∨ (s.sourceBytes = none ∧ E.getData sp = .ok sb)) →
      E.sourceToCode sb sp fn = .ok code → E.dontWrite = false → slPycData E s mt sb code = .error e →
      slFromSource E fn sp (some bp) (some mt) s = (none, .error e)) ∧
    (∀ sp bp mt s sb code d, (s.sourceBytes = some sb ∨ (s.sourceBytes = none ∧ E.getData sp = .ok sb)) →
      E.sourceToCode sb sp fn = .ok code → E.dontWrite = false → slPycData E s mt sb code = .ok d →
      (E.cacheBytecode sp bp d = .ok () →
        slFromSource E fn sp (some bp) (some mt) s = (some (sp, bp, d), .ok (.src code))) ∧
      (∀ e, E.cacheBytecode sp bp d = .error e → e.cls = "NotImplementedError" →
        slFromSource E fn sp (some bp) (some mt) s = (some (sp, bp, d), .ok (.src code))) ∧
      (∀ e, E.cacheBytecode sp bp d = .error e → e.cls ≠ "NotImplementedError" →
        slFromSource E fn sp (some bp) (some mt) s = (some (sp, bp, d), .error e))) ∧
    -- the data written
    (∀ s mt sb code h, s.hashBased = true → s.sourceHash = some h →
      slPycData E s mt sb code =
        Pyc.codeToHashPyc (.int (if s.checkSource then 1 else 0)) h (E.dumps code)) ∧
    (∀ s mt sb code, s.hashBased = true → s.sourceHash = none →
      slPycData E s mt sb code = (E.sourceHash sb >>= fun h =>
        Pyc.codeToHashPyc (.int (if s.checkSource then 1 else 0)) h (E.dumps code))) ∧
    (∀ s mt sb code, s.hashBased = false →
      slPycData E s mt sb code = Pyc.codeToTimestampPyc (.ok mt) (.ok sb.length) (E.dumps code))

theorem getCodeRules_proven : GetCodeRules := by
  intro E fn
  refine ⟨fun e h => ?_, fun sp e hf hc hn => ?_, fun sp e hf hc hn => ?_,
    fun sp bp e hf hc hs ho => ?_, fun sp bp e hf hc hs ho => ?_, fun sp bp st e hf hc hs hm => ?_,
    fun sp bp st mt e hf hc hs hm hd ho => ?_, fun sp bp st mt e hf hc hs hm hd ho => ?_,
    fun sp bp st mt data s hf hc hs hm hd hv => ?_, fun sp bp st mt data s e hf hc hs hm hd hv ho => ?_,
    fun sp bp st mt data s e hf hc hs hm hd hv ho => ?_, fun sp mt st data e hcl => ?_,
    fun sp mt st data flags hcl hb => ?_, fun sp mt st data flags hcl hb hmode => ?_,
    fun sp mt st data flags hcl hb hn hck => ?_, fun sp bp mt s => ?_,
    fun sp bp mt s sb e hsb hsc => ?_, fun sp bp mt s sb code hsb hsc hw => ?_,
    fun sp bp mt s sb code e hsb hsc hw hpd => ?_, fun sp bp mt s sb code d hsb hsc hw hpd => ?_,
    fun s mt sb code h hh hs => ?_, fun s mt sb code hh hs => ?_, fun s mt sb code hh => ?_⟩
  · simp [slGetCode, h]
  · cases hd : E.getData sp <;>
      simp [slGetCode, slFromSource, hf, hc, hn, hd, bind, Except.bind, Except.map]
    rename_i sb
    cases ht : E.sourceToCode sb sp fn <;> simp
  · simp [slGetCode, hf, hc, hn]
  · cases hd : E.getData sp <;>
      simp [slGetCode, slFromSource, hf, hc, hs, ho, hd, bind, Except.bind, Except.map]
    rename_i sb
    cases ht : E.sourceToCode sb sp fn <;> simp
  · simp [slGetCode, hf, hc, hs, ho]
  · simp [slGetCode, hf, hc, hs, hm]
  · simp [slGetCode, hf, hc, hs, hm, hd, ho]
  · simp [slGetCode, hf, hc, hs, hm, hd, ho]
  · simp [slGetCode, hf, hc, hs, hm, hd, hv]
  · simp [slGetCode, hf, hc, hs, hm, hd, hv, ho]
  · simp [slGetCode, hf, hc, hs, hm, hd, hv, ho]
  · simp [slValidate, hcl]
  · simp [slValidate, hcl, hb]
  · have hb' : flags % 2 ≠ 0 := by omega
    rcases hmode with h | ⟨h1, h2⟩
    · simp [slValidate, hcl, hb', h]
    · simp [slValidate, hcl, hb', h1, h2]
  · have hb' : flags % 2 ≠ 0 := by omega
    have hcond : (E.checkHash != "never" && ((flags / 2 % 2 != 0) || E.checkHash == "always")) = true := by
      rcases hck with h | h
      · simp [hn, h]
      · simp [hn, h]
    refine ⟨fun e hd => ?_, fun sb e hd hh => ?_, fun sb h hd hh => ?_⟩
    · simp only [slValidate, hcl, hb', hcond]; simp [hd, hb]
    · simp only [slValidate, hcl, hb', hcond]; simp [hd, hh, hb]
    · simp only [slValidate, hcl, hb', hcond]; simp [hd, hh, hb]
  · refine ⟨fun b hb => ?_, fun e hb hd => ?_⟩
    · simp [slFromSource, slPycData, hb]
    · simp [slFromSource, hb, hd]
  · rcases hsb with hsb | ⟨hsb, hd⟩ <;> simp [slFromSource, hsb, hsc, *]
  · rcases hsb with hsb | ⟨hsb, hd⟩ <;> rcases hw with hw | hw | hw <;>
      cases bp <;> cases mt <;> simp_all [slFromSource]
  · rcases hsb with hsb | ⟨hsb, hd⟩ <;> simp [slFromSource, hsb, hsc, hw, hpd, *]
  · refine ⟨fun hcb => ?_, fun e hcb hn => ?_, fun e hcb hn => ?_⟩ <;>
      rcases hsb with hsb | ⟨hsb, hd⟩ <;> simp [slFromSource, hsb, hsc, hw, hpd, hcb, *]
  · simp [slPycData, hh, hs, bind, Except.bind, pure, Except.pure]
  · simp [slPycData, hh, hs]
  · simp [slPycData, hh]

/-- `SourceLoader.source_to_code(data, path, fullname=None, *, _optimize=-1)`, `:805-812`, for
every `compile` (any fallible function of its arguments) and every argument types: the body has
one call and no branch; its result and exception are `compile`'s for the arguments `(data,
path, 'exec', dont_inherit=True, optimize=_optimize, module=fullname)` (clause 1), so two calls
that differ in `fullname` or `_optimize` reach `compile` with different `module` or `optimize`
(clause 2: the call is injective in all four passed values). -/
def SourceToCodeRules : Prop :=
  ∀ {D P N R : Type} (compile : CompileCall D P N → PyE R) (data : D) (path : P) (fullname : N)
    (opt : Int),
    slSourceToCode compile data path fullname opt =
      compile { source := data, filename := path, mode := "exec", dontInherit := true,
                optimize := opt, module := fullname } ∧
    (∀ data' path' fullname' opt',
      ((slSourceToCode (fun c => .ok c) data path fullname opt : PyE (CompileCall D P N)) =
        slSourceToCode (fun c => .ok c) data' path' fullname' opt') →
      data = data' ∧ path = path' ∧ fullname = fullname' ∧ opt = opt')

theorem sourceToCodeRules_proven : SourceToCodeRules := by
  intro D P N R compile data path fullname opt
  refine ⟨rfl, fun data' path' fullname' opt' h => ?_⟩
  simp [slSourceToCode] at h
  exact ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩

end PyLean.ImportSys.Ext
