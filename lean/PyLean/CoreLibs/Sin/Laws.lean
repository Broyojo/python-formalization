import PyLean.CoreLibs.Sin.Model

/-! What the functions of Sin do (Python/sysmodule.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Sin
open PyLean.CoreLibs.Flp (T cs)

/-- What is done for a dict: an object is made and stored for a key, or a type is made ready, with or without the flag that forbids to call it. -/
inductive Step (O S : Type) where
  | put (key : T) (value : St O S → Option O × St O S)
  | type (ty : Ty) (disallow : Bool)
/-- How steps end: all were done; an object could not be made or stored; a type could not be made ready -/
inductive Out | all | failed | noType
  deriving DecidableEq

section
variable {O S : Type} (W : World O S)
/-- An object that is there already -/
def is (o : O) : St O S → Option O × St O S := fun s => (some o, s)
/-- The steps are done in order, each in the state that the one before it left; the first that fails is the last one. -/
inductive Runs (d : O) : List (Step O S) → St O S → Out → St O S → Prop
  | over {s} : Runs d [] s .all s
  | lost {k f l s t} : f s = (none, t) → Runs d (.put k f :: l) s .failed t
  | refused {k f l s v t r u} : f s = (some v, t) → W.num (.store d k v) t = (r, u) → r < 0 → Runs d (.put k f :: l) s .failed u
  | put {k f l s v t r u o w} : f s = (some v, t) → W.num (.store d k v) t = (r, u) → 0 ≤ r → Runs d l u o w → Runs d (.put k f :: l) s o w
  | noType {ty b l s r t} : W.num (.init ty b) s = (r, t) → r < 0 → Runs d (.type ty b :: l) s .noType t
  | type {ty b l s r t o w} : W.num (.init ty b) s = (r, t) → 0 ≤ r → Runs d l t o w → Runs d (.type ty b :: l) s o w
/-- The objects come into the fields of o from number i on, each made in the state that the one before it left; the first that cannot be made is the last one, and the answer is false. -/
inductive Fills (o : O) : Nat → List (St O S → Option O × St O S) → St O S → Bool → St O S → Prop
  | over {i s} : Fills o i [] s true s
  | fails {i f l s t} : f s = (none, t) → Fills o i (f :: l) s false t
  | next {i f l s v t r u} : f s = (some v, t) → Fills o (i + 1) l (W.setItem o i (some v) t) r u → Fills o i (f :: l) s r u
/-- The items are made and stored one after the other from field i on, NULL too. -/
def stored (o : O) : Nat → List (Call O) → St O S → St O S
  | _, [], s => s
  | i, c :: l, s => stored o (i + 1) l (W.setItem o i (W.call c s).1 (W.call c s).2)
/-- 1 for 0, and 0 for another number; True and False -/
def no (n m : Int) : Prop := (n ≠ 0 → m = 0) ∧ (n = 0 → m = 1)
def bool (n : Int) (o : O) : Prop := (n ≠ 0 → o = W.true_) ∧ (n = 0 → o = W.false_)
/-- l is what the 22 fields of sys.flags are made of, in their order. -/
def Flags (c : Config) (l : List (St O S → Option O × St O S)) : Prop := ∃ writes user site env hash dev safe gil,
  no c.writeBytecode writes ∧ no c.userSiteDirectory user ∧ no c.siteImport site ∧ no c.useEnvironment env ∧
  (hash = 0 ∨ hash = 1) ∧ (hash = 0 ↔ c.useHashSeed ≠ 0 ∧ c.hashSeed = 0) ∧ bool W c.devMode dev ∧ bool W c.safePath safe ∧
  (W.gilDisabled = false → gil = W.call (.long 1)) ∧ (W.gilDisabled = true → (c.enableGil = -1 → gil = is W.nothing) ∧ (c.enableGil ≠ -1 → gil = W.call (.long c.enableGil))) ∧
  l = [W.call (.long c.parserDebug), W.call (.long c.inspect), W.call (.long c.interactive), W.call (.long c.optimizationLevel), W.call (.long writes), W.call (.long user), W.call (.long site), W.call (.long env),
    W.call (.long c.verbose), W.call (.long c.bytesWarning), W.call (.long c.quiet), W.call (.long hash), W.call (.long c.isolated), is dev, W.call (.long c.utf8Mode), W.call (.long c.warnDefaultEncoding), is safe, W.call (.long c.intMaxStrDigits),
    gil, W.call (.long c.threadInheritContext), W.call (.long c.contextAwareWarnings), W.call (.long c.lazyImports)]
/-- A step that is only done when the text is there -/
def given (key : T) (text : Option T) (make : T → Call O) : List (Step O S) := text.toList.map fun t => .put key (W.call (make t))
/-- The str of a text, or None for NULL -/
def orNone (text : Option T) (make : T → Call O) : St O S → Option O × St O S := text.elim (is W.nothing) fun t => W.call (make t)
def order : O := if W.bigEndian = true then W.id (cs "big") else W.id (cs "little")
def implSteps (versionInfo : O) : List (Step O S) :=
  [.put (cs "name") (W.call (.str (cs "cpython"))), .put (cs "cache_tag") (orNone W W.cacheTag .str), .put (cs "version") (is versionInfo), .put (cs "hexversion") (W.call (.long 51315440))] ++
  given W (cs "_multiarch") W.multiarch .str ++ [.put (cs "supports_isolated_interpreters") (is (if W.wasi = true then W.false_ else W.true_))]
def abiSteps : List (Step O S) :=
  [.put (cs "pointer_bits") (W.call (.long 64)), .put (cs "free_threaded") (is (if W.gilDisabled = true then W.true_ else W.false_)), .put (cs "debug") (is (if W.debug = true then W.true_ else W.false_)), .put (cs "byteorder") (is (order W))]
/-- The attributes of sys that _PySys_InitCore() makes in front of sys.version_info -/
def coreBefore (d : O) (hashInfo builtinNames stdlibNames : St O S → Option O × St O S) : List (Step O S) :=
  [.put (cs "__displayhook__") (W.call (.getKey d (cs "displayhook"))), .put (cs "__excepthook__") (W.call (.getKey d (cs "excepthook"))), .put (cs "__breakpointhook__") (W.call (.getKey d (cs "breakpointhook"))), .put (cs "__unraisablehook__") (W.call (.getKey d (cs "unraisablehook"))),
    .put (cs "version") (W.call (.str W.version)), .put (cs "hexversion") (W.call (.long 51315440)), .put (cs "_git") (W.call (.build (cs "(szz)") (cs "CPython") W.gitIdentifier W.gitVersion)), .put (cs "_framework") (W.call (.str W.framework)),
    .put (cs "api_version") (W.call (.long 1013)), .put (cs "copyright") (W.call (.str W.copyright)), .put (cs "platform") (W.call (.str W.platform)), .put (cs "maxsize") (W.call (.ssize 9223372036854775807)),
    .put (cs "float_info") (W.call .floatInfo), .put (cs "int_info") (W.call .intInfo), .type .hashInfo false, .put (cs "hash_info") hashInfo, .put (cs "maxunicode") (W.call (.long 1114111)),
    .put (cs "builtin_module_names") builtinNames, .put (cs "stdlib_module_names") stdlibNames, .put (cs "byteorder") (is (order W))] ++
  given W (cs "abiflags") W.abiflags .str ++ [.type .versionInfo true]
/-- The ones behind it -/
def coreAfter (versionInfo : O) (implInfo makeFlags abiInfo : St O S → Option O × St O S) : List (Step O S) :=
  [.put (cs "version_info") (is versionInfo), .put (cs "implementation") implInfo, .type .flags true, .put (cs "flags") makeFlags, .put (cs "float_repr_style") (is (if W.shortRepr = true then W.id (cs "short") else W.id (cs "legacy"))),
    .put (cs "thread_info") (W.call .threadInfo), .put (cs "abi_info") abiInfo, .type .asyncGenHooks false, .put (cs "meta_path") (W.call (.newList 0)), .put (cs "path_importer_cache") (W.call .newDict), .put (cs "path_hooks") (W.call (.newList 0))]
/-- The attributes of sys that _PySys_UpdateConfig() makes in front of sys.flags -/
def configSteps (c : Config) : List (Step O S) :=
  (if c.moduleSearchPathsSet = 0 then [] else [.put (cs "path") (W.call (.asList c.moduleSearchPaths))]) ++
  given W (cs "executable") c.executable .wide ++ given W (cs "_base_executable") c.baseExecutable .wide ++ given W (cs "prefix") c.prefix_ .wide ++ given W (cs "base_prefix") c.basePrefix .wide ++
  given W (cs "exec_prefix") c.execPrefix .wide ++ given W (cs "base_exec_prefix") c.baseExecPrefix .wide ++ given W (cs "platlibdir") c.platlibdir .wide ++
  [.put (cs "pycache_prefix") (orNone W c.pycachePrefix .wide), .put (cs "argv") (W.call (.asList c.argv)), .put (cs "orig_argv") (W.call (.asList c.origArgv)), .put (cs "warnoptions") (W.call (.asList c.warnoptions)),
    .put (cs "_xoptions") (W.call (.xoptions c.xoptions)), .put (cs "_stdlib_dir") (orNone W c.stdlibDir .wide)]
/-- A dict with these entries becomes a namespace object. -/
def Space (steps : List (Step O S)) (s : St O S) (r : Option O × St O S) : Prop := let n := W.call .newDict s
  (n.1 = none → r = (none, n.2)) ∧ ∀ d, n.1 = some d → ∀ o t, Runs W d steps n.2 o t → (o = .all → r = W.call (.namespace_ d) t) ∧ (o ≠ .all → r = (none, t))
/-- The two texts of _PySys_InitCore() -/
def coreError : Out → Status
  | .noType => .err (cs "_PySys_InitCore") (cs "failed to initialize a type")
  | _ => .err (cs "_PySys_InitCore") (cs "can't initialize sys module")
end

structure Fns where
  versionInfo : ∀ {O S : Type}, World O S → St O S → Option O × St O S
  setFlags : ∀ {O S : Type}, World O S → Config → O → St O S → Int × St O S
  makeFlags : ∀ {O S : Type}, World O S → Config → St O S → Option O × St O S
  implInfo : ∀ {O S : Type}, World O S → O → St O S → Option O × St O S
  abiInfo : ∀ {O S : Type}, World O S → St O S → Option O × St O S
  builtinNames : ∀ {O S : Type}, World O S → St O S → Option O × St O S
  stdlibNames : ∀ {O S : Type}, World O S → St O S → Option O × St O S
  stderr : ∀ {O S : Type}, World O S → O → St O S → Status × St O S
  initCore : ∀ {O S : Type}, World O S → (St O S → Option O × St O S) → Config → O → St O S → Status × St O S
  updateConfig : ∀ {O S : Type}, World O S → Config → O → St O S → Int × St O S
  create : ∀ {O S : Type}, World O S → (St O S → Option O × St O S) → Config → St O S → Status × Option O × St O S
  finiTypes : ∀ {O S : Type}, World O S → St O S → St O S
def fns : Fns := ⟨fun W => versionInfo_ W, fun W => setFlags_ W, fun W => makeFlags_ W, fun W => implInfo_ W, fun W => abiInfo_ W, fun W => builtinNames_ W, fun W => stdlibNames_ W, fun W => stderr_ W, fun W => initCore_ W, fun W => updateConfig_ W, fun W => create_ W, fun W => finiTypes_ W⟩

structure Law (F : Fns) : Prop where
  versionInfo : ∀ {O S : Type} (W : World O S) s, let n := W.call (.newSeq .versionInfo) s
    (n.1 = none → F.versionInfo W s = (none, n.2)) ∧
    ∀ v, n.1 = some v → let t := stored W v 0 [.long 3, .long 15, .long 2, .str (cs "final"), .long 0] n.2
      (t.exc = none → F.versionInfo W s = (some v, t)) ∧ (t.exc ≠ none → F.versionInfo W s = (none, t))
  setFlags : ∀ {O S : Type} (W : World O S) c flags s l ok t, Flags W c l → Fills W flags 0 l s ok t → (ok = true → F.setFlags W c flags s = (0, t)) ∧ (ok = false → F.setFlags W c flags s = (-1, t))
  makeFlags : ∀ {O S : Type} (W : World O S) c s, let n := W.call (.newSeq .flags) s
    (n.1 = none → F.makeFlags W c s = (none, n.2)) ∧
    ∀ f, n.1 = some f → let r := F.setFlags W c f n.2
      (r.1 < 0 → F.makeFlags W c s = (none, r.2)) ∧ (0 ≤ r.1 → F.makeFlags W c s = (some f, r.2))
  implInfo : ∀ {O S : Type} (W : World O S) v s, Space W (implSteps W v) s (F.implInfo W v s)
  abiInfo : ∀ {O S : Type} (W : World O S) s, Space W (abiSteps W) s (F.abiInfo W s)
  builtinNames : ∀ {O S : Type} (W : World O S) s, let n := W.call .builtinNames s
    (n.1 = none → F.builtinNames W s = (none, n.2)) ∧
    ∀ l, n.1 = some l → let r := W.num (.sort l) n.2
      (r.1 ≠ 0 → F.builtinNames W s = (none, r.2)) ∧ (r.1 = 0 → F.builtinNames W s = W.call (.asTuple l) r.2)
  stdlibNames : ∀ {O S : Type} (W : World O S) s, let n := W.call (.newTuple W.stdlibNames.length) s
    (n.1 = none → F.stdlibNames W s = (none, n.2)) ∧
    ∀ names, n.1 = some names → ∀ ok t, Fills W names 0 (W.stdlibNames.map fun t => W.call (.str t)) n.2 ok t →
      (ok = false → F.stdlibNames W s = (none, t)) ∧ (ok = true → F.stdlibNames W s = W.call (.callFunction W.frozenset (cs "(O)") names) t)
  stderr : ∀ {O S : Type} (W : World O S) d s, let fd := W.num .filenoStderr s; let p := W.call (.printer fd.1) fd.2
    let bad : Status := .err (cs "_PySys_SetPreliminaryStderr") (cs "can't set preliminary stderr")
    (p.1 = none → F.stderr W d s = (bad, p.2)) ∧
    ∀ v, p.1 = some v → ∀ o t, Runs W d [.put (cs "stderr") (is v), .put (cs "__stderr__") (is v)] p.2 o t → (o = .all → F.stderr W d s = (.ok, t)) ∧ (o ≠ .all → F.stderr W d s = (bad, t))
  initCore : ∀ {O S : Type} (W : World O S) hashInfo c d s o t, Runs W d (coreBefore W d hashInfo (F.builtinNames W) (F.stdlibNames W)) s o t →
    (o ≠ .all → F.initCore W hashInfo c d s = (coreError o, t)) ∧
    (o = .all → let v := F.versionInfo W t
      (v.1 = none → F.initCore W hashInfo c d s = (coreError .failed, v.2)) ∧
      ∀ x, v.1 = some x → ∀ o u, Runs W d (coreAfter W x (F.implInfo W x) (F.makeFlags W c) (F.abiInfo W)) v.2 o u →
        (o ≠ .all → F.initCore W hashInfo c d s = (coreError o, u)) ∧
        (o = .all → (u.exc ≠ none → F.initCore W hashInfo c d s = (coreError .failed, u)) ∧ (u.exc = none → F.initCore W hashInfo c d s = (.ok, u))))
  updateConfig : ∀ {O S : Type} (W : World O S) c d s o t, Runs W d (configSteps W c) s o t →
    (o ≠ .all → F.updateConfig W c d s = (-1, t)) ∧
    (o = .all → let n := W.call (.newSeq .flags) t
      (n.1 = none → F.updateConfig W c d s = (-1, n.2)) ∧
      ∀ f, n.1 = some f → let r := F.setFlags W c f n.2
        (r.1 < 0 → F.updateConfig W c d s = (-1, r.2)) ∧
        (0 ≤ r.1 → let a := W.num (.setAttr (cs "flags") f) r.2
          (a.1 < 0 → F.updateConfig W c d s = (-1, a.2)) ∧
          (0 ≤ a.1 → ∀ o u, Runs W d [.put (cs "dont_write_bytecode") (is (if c.writeBytecode = 0 then W.true_ else W.false_))] a.2 o u →
            (o = .all ∧ u.exc = none → F.updateConfig W c d s = (0, u)) ∧ (¬(o = .all ∧ u.exc = none) → F.updateConfig W c d s = (-1, u)))))
  create : ∀ {O S : Type} (W : World O S) hashInfo c s, let r := F.create W hashInfo c s
    let fails (u : St O S) : Prop := r = (.err (cs "_PySys_Create") (cs "can't initialize sys module"), none, u)
    let m := W.call .modules s
    (m.1 = none → fails m.2) ∧
    ∀ modules, m.1 = some modules → let y := W.call (.module (cs "sys") 1013) m.2
      (y.1 = none → r = (.err (cs "_PySys_Create") (cs "failed to create a module object"), none, y.2)) ∧
      ∀ sys, y.1 = some sys → let g := W.call (.moduleDict sys) y.2
        (g.1 = none → fails g.2) ∧
        ∀ d, g.1 = some d → let k := W.call (.copy d) { g.2 with sysdict := some d }; let k' := { k.2 with sysdictCopy := k.1 }
          (k.1 = none → fails k') ∧
          (k.1 ≠ none → ∀ o t, Runs W d [.put (cs "modules") (is modules), .put (cs "lazy_modules") (W.call .lazyModules)] k' o t →
            (o ≠ .all → fails t) ∧
            (o = .all → let e := F.stderr W d t
              (e.1 ≠ .ok → r = (e.1, none, e.2)) ∧
              (e.1 = .ok → let i := F.initCore W hashInfo c d e.2
                (i.1 ≠ .ok → r = (i.1, none, i.2)) ∧
                (i.1 = .ok → let x := W.num (.fixup sys (cs "sys") modules) i.2
                  (x.1 < 0 → fails x.2) ∧
                  (0 ≤ x.1 → ∀ o t, Runs W d [.put (cs "monitoring") (W.call .monitoring)] x.2 o t →
                    (o ≠ .all → fails t) ∧
                    (o = .all → let j := W.call (.module (cs "sys._jit") 1013) t
                      (j.1 = none → fails j.2) ∧
                      ∀ jit, j.1 = some jit → let z := W.num (.store d (cs "_jit") jit) j.2
                        (z.1 ≠ 0 → fails z.2) ∧ (z.1 = 0 → r = (.ok, some sys, z.2))))))))
  finiTypes : ∀ {O S : Type} (W : World O S) s, F.finiTypes W s = [Ty.versionInfo, .flags, .hashInfo, .asyncGenHooks].foldl (fun s t => W.fini t s) s
end PyLean.CoreLibs.Sin
