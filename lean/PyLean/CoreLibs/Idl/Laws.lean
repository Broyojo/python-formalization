import PyLean.CoreLibs.Idl.Model

/-! What the functions of Idl do (Python/importdl.c and Python/dynload_shlib.c, CPython 3.15.2). `r` is always the answer with the state that is left. -/

namespace PyLean.CoreLibs.Idl
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Irx (Info Cls)

section
variable {O S : Type}
/-- After a call that gives something or NULL -/
def Then {A : Type} (c : Option A × St O S) (fails : St O S → Prop) (next : A → St O S → Prop) : Prop :=
  (c.1 = none → fails c.2) ∧ ∀ a, c.1 = some a → next a c.2
variable (W : World O S)
/-- The encoded name: '-' becomes '_' in the bytes. -/
def Replaced (e : O) (b : Bool) (s : St O S) (r : (Option O × Option Bool) × St O S) : Prop := r.1.1 = (W.call (.replace e '-' '_') s).1 ∧ r.1.2 = some b ∧ r.2 = (W.call (.replace e '-' '_') s).2
/-- The short name, in ASCII, and in Punycode only when ASCII gives a UnicodeEncodeError -/
def ShortSays (name : O) (s : St O S) (r : (Option O × Option Bool) × St O S) : Prop :=
  (∀ e, (W.call (.encode name (cs "ascii")) s).1 = some e → Replaced W e false (W.call (.encode name (cs "ascii")) s).2 r) ∧
  ((W.call (.encode name (cs "ascii")) s).1 = none → let s := (W.call (.encode name (cs "ascii")) s).2
    (s.exc.any W.isEncodeError = false → r = ((none, none), s)) ∧
    (s.exc.any W.isEncodeError = true → Then (W.call (.encode name (cs "punycode")) { s with exc := none }) (fun s => r = ((none, none), s)) fun e s => Replaced W e true s r))
def EncodedSays (name : O) (s : St O S) (r : (Option O × Option Bool) × St O S) : Prop :=
  let fails (s : St O S) : Prop := r = ((none, none), s)
  let n := W.num (.length name) s
  (n.1 < 0 → fails n.2) ∧ (0 ≤ n.1 → let d := W.num (.findChar name '.' 0 n.1 (-1)) n.2
    (d.1 < -1 → fails d.2) ∧ (d.1 = -1 → ShortSays W name d.2 r) ∧ (0 ≤ d.1 → Then (W.call (.substring name (d.1 + 1) n.1) d.2) fails fun short s => ShortSays W short s r))
/-- The references of these fields go, one after the other; a field of NULL has none. -/
def Drops : List (Option O) → St O S → St O S → Prop
  | [], s, r => r = s
  | none :: l, s, r => Drops l s r
  | some o :: l, s, r => Drops l (W.eff (.drop o) s) r
def HooksSays (i : Info O) (fp : Option Nat) (find : T → T → Info O → Option Nat → St O S → Option (Option Nat × St O S)) (s : St O S) (r : Option ((Int × Option Nat × Option Nat) × St O S)) : Prop :=
  let name := W.bytes i.nameEncoded
  let pres := if i.nonascii then (cs "PyModExportU", cs "PyInitU") else (cs "PyModExport", cs "PyInit")
  let a := find pres.1 name i fp s
  (a = none → r = none) ∧ ∀ x s, a = some (x, s) → (∀ f, x = some f → r = some ((2, none, some f), s)) ∧ (x = none →
    (s.exc ≠ none → r = some ((-1, none, none), s)) ∧ (s.exc = none → let b := find pres.2 name i fp s
      (b = none → r = none) ∧ ∀ y s, b = some (y, s) → (∀ f, y = some f → r = some ((1, some f, none), s)) ∧ (y = none →
        (s.exc ≠ none → r = some ((-1, none, none), s)) ∧
        (s.exc = none → Then (W.call (.text (cs "dynamic module does not define module export function (%s_%s or %s_%s)") [pres.1, name, pres.2, name]) s)
          (fun s => r = some ((-1, none, none), s)) fun m s => r = some ((-1, none, none), W.eff (.importError m i.name i.filename) s)))))
/-- dlopen() gives a handle, and then the function is looked up; or an ImportError is made of the text of dlerror(). -/
def OpenSays (path name short : T) (s : St O S) (r : Option Nat × St O S) : Prop :=
  let h := W.dlopen path (W.flags s.out) s
  (∀ a, h.1 = some a → r = W.dlsym a name h.2) ∧ (h.1 = none → let e := W.dlerror h.2
    let null (s : St O S) : Prop := r = (none, s)
    let next (t : T) : Prop := Then (W.call (.decodeLocale t (cs "surrogateescape")) e.2) null fun msg s => Then (W.call (.str short) s) null fun mod s => Then (W.call (.decodeFs path) s) null fun p s => r = (none, W.eff (.importError msg mod (some p)) s)
    (∀ t, e.1 = some t → next t) ∧ (e.1 = none → next (cs "unknown dlopen() error")))
def SharedSays (pre short path : T) (fp : Option Nat) (s : St O S) (r : Option Nat × St O S) : Prop :=
  ∀ p, ('/' ∈ path → p = path) → ('/' ∉ path → p = cs "./" ++ path.take 255) → let name := pre.take 20 ++ cs "_" ++ short.take 200
  (fp = none → OpenSays W p name short s r) ∧ ∀ f, fp = some f → ((W.num (.fstat f) s).1 = -1 → r = (none, (W.num (.fstat f) s).2)) ∧ ((W.num (.fstat f) s).1 ≠ -1 → OpenSays W p name short (W.num (.fstat f) s).2 r)
/-- An error of a run: its kind, the kind of the module, and the exception, which is not set any more; a module that is there goes. -/
def Fails (kind : Nat) (m : Option O) (error : Nat) (s : St O S) (r : (Int × Res O) × St O S) : Prop :=
  r.1 = (-1, ⟨none, none, kind, some (error, s.exc)⟩) ∧ (m = none → r.2 = { s with exc := none }) ∧ ∀ o, m = some o → r.2 = W.eff (.drop o) { s with exc := none }
def RunSays (p0 : Nat) (i : Info O) (s : St O S) (r : (Int × Res O) × St O S) : Prop :=
  let c := W.swap i.newcontext s
  let m := W.init p0 c.2
  let s := (W.swap c.1 m.2).2
  (m.1 = none → (s.exc ≠ none → Fails W 1 none 0 s r) ∧ (s.exc = none → Fails W 1 none 1 s r)) ∧ ∀ o, m.1 = some o →
    (s.exc ≠ none → Fails W 1 none 2 s r) ∧ (s.exc = none → (W.typeNull o s.out = true → Fails W 3 none 3 s r) ∧ (W.typeNull o s.out = false →
      (W.isDef o s.out = true → r = ((0, ⟨some o, none, 2, none⟩), s)) ∧ (W.isDef o s.out = false →
        (i.nonascii = true → Fails W 2 none 4 s r) ∧ (i.nonascii = false → (W.isModule o s.out = false → Fails W 1 (some o) 5 s r) ∧ (W.isModule o s.out = true → let d := W.call (.defOf o) s
          (d.1 = none → Fails W 1 (some o) 6 { d.2 with exc := none } r) ∧ ∀ x, d.1 = some x → r = ((0, ⟨some x, some o, 1, none⟩), d.2))))))
end

structure Fns where
  encoded : ∀ {O S : Type}, World O S → O → St O S → (Option O × Option Bool) × St O S
  clear : ∀ {O S : Type}, World O S → Part O → St O S → Part O × St O S
  info : ∀ {O S : Type}, World O S → O → Option O → Nat → St O S → (Int × Option (Info O)) × St O S
  builtin : ∀ {O S : Type}, World O S → O → St O S → (Int × Option (Info O)) × St O S
  core : ∀ {O S : Type}, World O S → O → St O S → (Int × Option (Info O)) × St O S
  spec : ∀ {O S : Type}, World O S → O → St O S → (Int × Option (Info O)) × St O S
  resClear : ∀ {O : Type}, Res O → Res O
  setError : ∀ {O S : Type}, Res O → Nat → St O S → Res O × St O S
  apply : ∀ {O S : Type}, World O S → Res O → T → St O S → Option (Res O × St O S)
  shared : ∀ {O S : Type}, World O S → T → T → T → Option Nat → St O S → Option Nat × St O S
  find : ∀ {O S : Type}, World O S → T → T → Info O → Option Nat → St O S → Option (Option Nat × St O S)
  hooks : ∀ {O S : Type}, World O S → Info O → Option Nat → St O S → Option ((Int × Option Nat × Option Nat) × St O S)
  run : ∀ {O S : Type}, World O S → Nat → Info O → St O S → (Int × Res O) × St O S
def fns : Fns := ⟨encoded_, clear_, info_, builtin_, core_, spec_, resClear_, setError_, apply_, shared_, find_, hooks_, run_⟩

/-- _Py_ext_module_loader_info_init(): each failure leaves *p_info as it is, and the references of the fields that were set go. -/
def InfoSays {O S : Type} (F : Fns) (W : World O S) (name : O) (filename : Option O) (origin : Nat) (s : St O S) (r : (Int × Option (Info O)) × St O S) : Prop :=
  let fails (l : List (Option O)) (s : St O S) : Prop := r.1 = (-1, none) ∧ Drops W l s r.2
  (W.isStr name = false → fails [] (W.eff (.typeError (cs "module name must be a string")) s)) ∧ (W.isStr name = true → let e := F.encoded W name s
    (e.1.1 = none → fails [some name] e.2) ∧ ∀ x, e.1.1 = some x → Then (W.utf8 name e.2) (fails [some name, some x]) fun c s =>
      let b : Bool := e.1.2 = some true
      (filename = none → r = ((0, some ⟨none, none, name, x, name, origin, b, some c⟩), s)) ∧ ∀ f, filename = some f →
        (W.isStr f = false → fails [some name, some x] (W.eff (.typeError (cs "module filename must be a string")) s)) ∧
        (W.isStr f = true → Then (W.call (.encodeFs f) s) (fails [some f, some name, some x]) fun y s => r = ((0, some ⟨some f, some y, name, x, f, origin, b, some c⟩), s)))

structure Law (F : Fns) : Prop where
  encoded : ∀ {O S : Type} (W : World O S) name s, EncodedSays W name s (F.encoded W name s)
  clear : ∀ {O S : Type} (W : World O S) (i : Part O) s, (F.clear W i s).1 = ⟨none, none, none, none, i.path, i.origin, i.nonascii, i.newcontext⟩ ∧ Drops W [i.filename, i.filenameEncoded, i.name, i.nameEncoded] s (F.clear W i s).2
  info : ∀ {O S : Type} (W : World O S) name filename origin s, InfoSays F W name filename origin s (F.info W name filename origin s)
  builtin : ∀ {O S : Type} (W : World O S) name s, Then (W.call (.encode name (cs "ascii")) s) (fun u => F.builtin W name s = ((-1, none), u)) fun e u => F.builtin W name s = ((0, some ⟨none, none, name, e, name, 2, false, none⟩), u)
  core : ∀ {O S : Type} (W : World O S) name s, Then (W.call (.encode name (cs "ascii")) s) (fun u => F.core W name s = ((-1, none), u)) fun e u => F.core W name s = ((0, some ⟨none, none, name, e, name, 1, false, none⟩), u)
  spec : ∀ {O S : Type} (W : World O S) spec s, Then (W.call (.attr spec (cs "name")) s) (fun u => F.spec W spec s = ((-1, none), u)) fun name u =>
    Then (W.call (.attr spec (cs "origin")) u) (fun u => F.spec W spec s = ((-1, none), u)) fun file u => F.spec W spec s = F.info W name (some file) 3 u
  resClear : ∀ {O : Type} (r : Res O), F.resClear r = ⟨none, none, 0, none⟩
  setError : ∀ {O S : Type} (r : Res O) kind (s : St O S), F.setError r kind s = (⟨r.definition, r.module, if kind = 3 then 3 else r.kind, some (kind, s.exc)⟩, { s with exc := none })
  apply : ∀ {O S : Type} (W : World O S) (r : Res O) name s, (r.err = none → F.apply W r name s = none) ∧
    (r.err = some (0, none) → F.apply W r name s = none) ∧ (∀ e, r.err = some (0, some e) → F.apply W r name s = some (F.resClear r, { s with exc := some e })) ∧
    (∀ k m, (k, m) ∈ [(1, cs "initialization of %s failed without raising an exception"), (2, cs "initialization of %s raised unreported exception"), (3, cs "init function of %s returned uninitialized object"),
        (4, cs "initialization of %s did not return PyModuleDef"), (5, cs "initialization of %s did not return an extension module"), (6, cs "initialization of %s did not return a valid extension module")] →
      (r.err = some (k, none) → F.apply W r name s = some (F.resClear r, W.eff (.format m name) s)) ∧
      ∀ e, r.err = some (k, some e) → F.apply W r name s = some (F.resClear r, W.eff (.fromCause m name) { s with exc := some e })) ∧
    ∀ k e, 7 ≤ k → r.err = some (k, e) → F.apply W r name s = some (F.resClear r, W.eff (.format (cs "loading %s failed due to init function") name) s)
  shared : ∀ {O S : Type} (W : World O S) pre short path fp s, SharedSays W pre short path fp s (F.shared W pre short path fp s)
  find : ∀ {O S : Type} (W : World O S) pre name (i : Info O) fp s, (i.filenameEncoded = none → F.find W pre name i fp s = none) ∧ ∀ f, i.filenameEncoded = some f → F.find W pre name i fp s = some (F.shared W pre name (W.bytes f) fp s)
  hooks : ∀ {O S : Type} (W : World O S) (i : Info O) fp s, HooksSays W i fp (F.find W) s (F.hooks W i fp s)
  run : ∀ {O S : Type} (W : World O S) p0 (i : Info O) s, RunSays W p0 i s (F.run W p0 i s)
end PyLean.CoreLibs.Idl
