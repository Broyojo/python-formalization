import PyLean.CoreLibs.Lzo.Model

/-! What the functions of Objects/lazyimportobject.c do (CPython 3.15.2). `r` is always the answer with the state that is left. -/

namespace PyLean.CoreLibs.Lzo

section
variable {O S : Type}
/-- After a call that works or fails -/
def Ok (c : Bool × St O S) (fails next : St O S → Prop) : Prop := (c.1 = false → fails c.2) ∧ (c.1 = true → next c.2)
/-- After a call that gives something or NULL -/
def Then {A : Type} (c : Option A × St O S) (fails : St O S → Prop) (next : A → St O S → Prop) : Prop := (c.1 = none → fails c.2) ∧ ∀ a, c.1 = some a → next a c.2
/-- After a look for something -/
def Look {A : Type} (c : Got A × St O S) (fails missing : St O S → Prop) (next : A → St O S → Prop) : Prop := (c.1 = .bad → fails c.2) ∧ (c.1 = .missing → missing c.2) ∧ ∀ a, c.1 = .found a → next a c.2
variable [DecidableEq O] (W : World O S)
/-- A new str with this text is the result, or NULL. -/
def Makes (t : Str) (s : St O S) (r : R O S Str) : Prop := Ok (W.try_ (.str t) s) (fun s => r = (none, s)) fun s => r = (some t, s)
/-- The object that _PyLazyImport_New() makes: it is not active, and everything else stays. -/
def Fresh (z : Nat → Lz O) (s : St O S) (r : Option (R O S (Lz O))) : Prop := Then (W.new s) (fun s => r = some (none, s)) fun i s => r = some (some (z i), { s with active := fun j => if j = i then false else s.active j })
/-- The end of lazy_import_get_loaded_attr(): an exception of the class Exception is cleared. -/
def Ends (r : R O S (Obj O)) (a : Option (Obj O)) (s : St O S) : Prop := r.1 = a ∧ (s.exc.any W.isException = true → r.2 = { s with exc := none }) ∧ (s.exc.any W.isException = false → r.2 = s)
def LoadedSays (name attr : Str) (s : St O S) (r : R O S (Obj O)) : Prop :=
  let null (s : St O S) : Prop := Ends W r none s
  (W.modules s.out = none → r = (none, s)) ∧ ∀ ms, W.modules s.out = some ms → Look (W.get (.item ms name) s) null null fun m s =>
    (W.isModule m s.out = false → null s) ∧ (W.isModule m s.out = true →
      let rest (spec : Option (Obj O)) (s : St O S) : Prop := let i := W.num (.isInitializing spec) s
        (i.1 ≠ 0 → null i.2) ∧ (i.1 = 0 → (W.modules i.2.out ≠ some ms → null i.2) ∧ (W.modules i.2.out = some ms → Look (W.get (.item ms name) i.2) null null fun c s =>
          (c ≠ m → null s) ∧ (c = m → Look (W.get (.dictItem (W.dict m) attr) s) null null fun a s => (∀ z, a = .lazy z → null s) ∧ ((∀ z, a ≠ .lazy z) → Ends W r (some a) s))))
      Look (W.get (.attr m (u "__spec__")) s) null (rest none) fun x => rest (some x))
end

structure Fns where
  new : ∀ {O S : Type} [DecidableEq O], World O S → Option (O × Int) → Option O → Option (Obj O) → FromArg O → St O S → Option (R O S (Lz O))
  loaded : ∀ {O S : Type} [DecidableEq O], World O S → Str → Str → St O S → R O S (Obj O)
  lazyFrom : ∀ {O S : Type} [DecidableEq O], World O S → Option (O × Int) → Lz O → Str → St O S → Option (R O S (Obj O))
  path : ∀ {O S : Type} [DecidableEq O], World O S → Lz O → St O S → R O S Str
  name : ∀ {O S : Type} [DecidableEq O], World O S → Lz O → St O S → R O S Str
  repr : ∀ {O S : Type} [DecidableEq O], World O S → Lz O → St O S → R O S Str
  getattro : ∀ {O S : Type} [DecidableEq O], World O S → Lz O → Obj O → St O S → R O S (Obj O)
  isResolving : ∀ {O S : Type}, Lz O → St O S → Int
  isActive : ∀ {O S : Type}, Lz O → St O S → Int
  result : ∀ {O S : Type}, Load O S → Option (Obj O) → St O S → R O S (Obj O)
  replay : ∀ {O S : Type} [DecidableEq O], World O S → Load O S → Obj O → Lz O → St O S → R O S (Obj O)
  cause : ∀ {O S : Type} [DecidableEq O], World O S → Lz O → St O S → St O S
  resolve : ∀ {O S : Type} [DecidableEq O], World O S → Load O S → Lz O → Bool → St O S → (Option (Obj O) × Option (Obj O)) × St O S
  load : ∀ {O S : Type} [DecidableEq O], World O S → Load O S → Nat → Load O S
  method : ∀ {O S : Type}, Load O S → Lz O → Option O → St O S → R O S (Obj O)
  child : ∀ {O S : Type} [DecidableEq O], World O S → Load O S → O → Str → Option O → Int → Str → St O S → R O S (Obj O)
  replace : ∀ {O S : Type} [DecidableEq O], World O S → Lz O → Str → O → Obj O → Obj O → St O S → Int × St O S
  reify : ∀ {O S : Type} [DecidableEq O], World O S → Load O S → Lz O → Str → O → St O S → R O S (Obj O)
def fns : Fns := ⟨new_, loaded_, lazyFrom_, path_, name_, repr_, getattro_, isResolving_, isActive_, result_, replay_, cause_, resolve_, load_, method_, child_, replace_, reify_⟩

section
variable {O S : Type} [DecidableEq O] (F : Fns) (W : World O S)
/-- lz_attr for a fromlist: NULL for NULL and None, a tuple, and the text of a str, of a subclass too -/
def Listed (fromlist : FromArg O) (a : Option (Attr O)) : Prop := (fromlist = .null ∧ a = none) ∨ (∃ x, fromlist = .attr x ∧ a = some x) ∨ ∃ x t, fromlist = .other x ∧ strOf W x = some t ∧ a = some (.str t)
/-- _PyLazyImport_New(). A str of a subclass counts as a str, in name and in fromlist. The assertions say that a root gets builtins, and a projection none and a str; for other arguments nothing is said. -/
def NewSays (frame : Option (O × Int)) (builtins : Option O) (name : Option (Obj O)) (fromlist : FromArg O) (s : St O S) (r : Option (R O S (Lz O))) : Prop :=
  let refuses (t : Str) : Prop := r = some (none, W.eff (.error .typeError t) s)
  (name = none ∨ (∃ o, name = some (.other o) ∧ W.textOf o = none) → refuses (u "expected str or lazy_import for name")) ∧
  ((∃ x t, name = some x ∧ strOf W x = some t) ∨ (∃ z, name = some (.lazy z)) → (∃ x, fromlist = .other x ∧ strOf W x = none) → refuses (u "lazy_import: fromlist must be None, a string, or a tuple")) ∧
  ∀ c f a, (frame = none → c = none ∧ f = -1) → (∀ x, frame = some x → c = some x.1 ∧ f = x.2) → Listed W fromlist a →
    (∀ x n b, name = some x → strOf W x = some n → builtins = some b → Fresh W (fun i => .root i b n a c f) s r) ∧
    ∀ z t, name = some (.lazy z) → builtins = none → a = some (.str t) → Fresh W (fun i => .proj i z t c f) s r
/-- _PyEval_LazyImportFrom(): an attribute that is there already for `from a import b`, and else a projection -/
def LazyFromSays (frame : Option (O × Int)) (z : Lz O) (name : Str) (s : St O S) (r : Option (R O S (Obj O))) : Prop :=
  let fresh (s : St O S) : Prop := r = (F.new W frame none (some (.lazy z)) (.attr (.str name)) s).map fun r => (r.1.map .lazy, r.2)
  (∀ i b n o k c f, z = .root i b n (some (.tuple o (k + 1))) c f → Then (F.loaded W n name s) (fun s => (s.exc ≠ none → r = some (none, s)) ∧ (s.exc = none → fresh s)) fun o s => r = some (some o, s)) ∧
  ((∀ i b n o k c f, z ≠ .root i b n (some (.tuple o (k + 1))) c f) → fresh s)
/-- lazy_import_path(): the names with '.' between them; for a root with a fromlist its name, and for another one the part in front of the first '.' -/
def PathSays : Lz O → St O S → R O S Str → Prop
  | .proj _ z a _ _, s, r => Ok (W.try_ (.enter (u " while getting the name of a lazy import")) s) (fun s => r = (none, s)) fun s => Then (F.path W z s) (fun s => r = (none, W.eff .leave s)) fun b s => Makes W (b ++ u "." ++ a) (W.eff .leave s) r
  | .root _ _ n a _ _, s, r => (named a = true → r = (some n, s)) ∧ (named a = false → Ok (W.try_ (.find n) s) (fun s => r = (none, s)) fun s =>
      (46 ∉ n → r = (some n, s)) ∧ ∀ top rest, n = top ++ 46 :: rest → 46 ∉ top → Makes W top s r)
def NameSays : Lz O → St O S → R O S Str → Prop
  | z@(.proj ..), s, r => r = F.path W z s
  | .root _ _ n a _ _, s, r => (named a = true → Makes W (n ++ u "...") s r) ∧ (named a = false → r = (some n, s))
/-- lazy_import_add_exception_cause(): the exception e stays the one that is set, whatever fails; it gets a note when it has a chain, and else an ImportError as its cause. -/
def CauseSays (z : Lz O) (s r : St O S) : Prop :=
  (s.exc = none ∨ z.code = none ∨ z.offset < 0 → r = s) ∧ ∀ e c, s.exc = some e → z.code = some c → 0 ≤ z.offset →
    let ends (s : St O S) : Prop := r = { s with exc := some e }
    let file := cstr (W.fileOf c); let func := cstr (W.funcOf c)
    Then (F.name W z { s with exc := none }) ends fun n s => Ok (W.try_ (.utf8 (W.fileOf c)) s) ends fun s => Ok (W.try_ (.utf8 (W.funcOf c)) s) ends fun s =>
      (W.chained e s.out = true → let t := u "lazy import of '" ++ n ++ u "' declared in " ++ func ++ u " at " ++ file ++ u ":" ++ dec (W.line c z.offset)
        Ok (W.try_ (.str t) s) ends fun s => Look (W.get (.attr (.other e) (u "__notes__")) s) ends (fun s => ends (W.eff (.note e t) s)) fun l s =>
          let k := W.num (.notesContain l t) s; (k.1 = 0 → ends (W.eff (.note e t) k.2)) ∧ (k.1 ≠ 0 → ends k.2)) ∧
      (W.chained e s.out = false → let t := u "lazy import of '" ++ n ++ u "' raised an exception during resolution"
        Ok (W.try_ (.str t) s) ends fun s => let x := W.call (.importError t) s
          ((∀ o, x.1 ≠ some (.other o)) → ends x.2) ∧ ∀ o, x.1 = some (.other o) → let s := W.eff (.traceback func file (W.line c z.offset)) { x.2 with exc := some o }; ends (W.eff (.setCause e s.exc) { s with exc := none }))
/-- The packages in front of a name, for the places of '.' in it, one after the other. k gets whether each has `__path__` and its name as `__name__`, and whether all are there. -/
def Walk (n : Str) (k : Bool → Bool → St O S → Prop) : List Nat → St O S → Prop
  | [], s => k true true s
  | i :: l, s => Ok (W.try_ (.str (n.take i)) s) (k true false) fun s => Then (F.loaded W (n.take i) (u "__name__") s) (k true false) fun c s =>
      let p := F.loaded W (n.take i) (u "__path__") s
      let f := W.try_ (.find n) p.2
      (p.1 = none ∨ same W c (n.take i) = false → k false true f.2) ∧ (p.1 ≠ none → same W c (n.take i) = true → Ok f (k true true) (Walk n k l))
/-- The name that is given to the import. null is for NULL. -/
def Short (n : Str) (s : St O S) (null : St O S → Prop) (k : Str → St O S → Prop) : Prop := Ok (W.try_ (.find n) s) null fun s =>
  (46 ∉ n → k n s) ∧ (46 ∈ n → Walk F W n (fun regular complete s => let x := F.loaded W n (u "__name__") s
    (x.2.exc ≠ none → null x.2) ∧ (x.2.exc = none →
      (regular = true ∧ (complete = false ∨ x.1 = none) → Ok (W.try_ (.str (top n)) x.2) null fun s => (s.exc ≠ none → null s) ∧ (s.exc = none → k (top n) s)) ∧
      (¬(regular = true ∧ (complete = false ∨ x.1 = none)) → k n x.2))) (dots n) s)
/-- From `done` on: an error gets its cause, a result makes the name leave sys.lazy_modules; z leaves the set of this thread. -/
def Finish (z : Lz O) (held : Bool) (o : Option (Obj O)) (s : St O S) (k : Option (Obj O) → St O S → Prop) : Prop :=
  let drop (o : Option (Obj O)) (s : St O S) : Prop := (held = false → k o (W.eff .leave s)) ∧ (held = true → Ok (W.try_ (.discard z.id) s) (fun s => k none (W.eff .leave s)) fun s => k o (W.eff .leave { s with resolving := without z.id s.resolving }))
  (o = none → drop none (F.cause W z s)) ∧ ∀ v, o = some v → Then (F.path W z s) (drop none) fun p s => let d := W.num (.discardLazy p) s; (d.1 < 0 → drop none d.2) ∧ (0 ≤ d.1 → drop (some v) d.2)
/-- What the import gave, the result of it when this is a lazy import, and then the names of the projections. k gets the object, and the module for *imported_module. -/
def Second (load : Load O S) (z : Lz O) (want : Bool) (f : Obj O) (k : Option (Obj O) → Option (Obj O) → St O S → Prop) (o : Option (Obj O)) (s : St O S) : Prop :=
  Then (F.result load o s) (k none none) fun x s => let t := F.replay W load x z s
    let next (m : Option (Obj O)) : Prop := (z.first = none → k (some x) m s) ∧ (z.first ≠ none → k t.1 m t.2)
    (want = true ∧ W.isModule x s.out = true ∧ W.isDefault f s.out = true → next (some x)) ∧ (¬(want = true ∧ W.isModule x s.out = true ∧ W.isDefault f s.out = true) → next none)
/-- The import for the name n. When n is the first package only, the root is active from now on, and the whole name is imported when this is no package; else the name is no pending child any more. -/
def Fetch (load : Load O S) (z : Lz O) (want : Bool) (f : Obj O) (globals : Option O) (fl : From O) (n : Str) (s : St O S) (k : Option (Obj O) → Option (Obj O) → St O S → Prop) : Prop :=
  let second := Second F W load z want f k
  let again (s : St O S) : Prop := second (W.call (.import_ f globals z.rootName fl) s).1 (W.call (.import_ f globals z.rootName fl) s).2
  Then (W.call (.import_ f globals n fl) s) (second none) fun o s =>
    (n ≠ z.rootName → ∀ s', s' = { s with active := fun j => if j = z.rootId then true else s.active j, hasSub := true } →
      (W.isExactModule o s'.out = false → again s') ∧ (W.isExactModule o s'.out = true → let p := W.num (.contains (W.dict o) (u "__path__")) s'
        (p.1 < 0 → second none p.2) ∧ (p.1 = 0 → again p.2) ∧ (0 < p.1 → second (some o) p.2))) ∧
    (n = z.rootName → (W.isDefault f s.out = false → second (some o) s) ∧ (W.isDefault f s.out = true → let c := W.num (.clearSub n) s; (c.1 < 0 → second none c.2) ∧ (0 ≤ c.1 → second (some o) c.2)))
/-- After an error: nothing for *imported_module -/
def Failed (z : Lz O) (held : Bool) (r : (Option (Obj O) × Option (Obj O)) × St O S) (s : St O S) : Prop := Finish F W z held none s fun o s => r = ((o, none), s)
/-- The import with the fromlist fl: `__import__` of lz_builtins, a shorter name for a plain import by the import function of the interpreter, and the rest. -/
def Import (load : Load O S) (z : Lz O) (want : Bool) (r : (Option (Obj O) × Option (Obj O)) × St O S) (fl : From O) (s : St O S) : Prop :=
  let fails := Failed F W z true r
  Look (W.get (.item z.builtins (u "__import__")) s) fails (fun s => fails (W.eff (.error .importError (u "__import__ not found")) s)) fun f s' =>
    let fetch (n : Str) (x : St O S) : Prop := Fetch F W load z want f (W.globals s.out) fl n x fun o m x => Finish F W z true o x fun o x => r = ((o, m), x)
    let plain := z.first = none ∧ noNames z.rootAttr = true ∧ W.isDefault f s'.out = true ∧ z.builtins = W.interpBuiltins s'.out
    (plain → Short F W z.rootName s' fails fetch) ∧ (¬plain → fetch z.rootName s')
/-- z goes into the set of this thread. For `from a import b, c` the fromlist has only the name that is asked for first. -/
def Run (load : Load O S) (z : Lz O) (want : Bool) (r : (Option (Obj O) × Option (Obj O)) × St O S) (s : St O S) : Prop := Ok (W.try_ (.setAdd z.id) s) (Failed F W z true r) fun s =>
  let s := { s with resolving := s.resolving.map (z.id :: ·) }
  (∀ a, z.first = some a → isTuple z.rootAttr = true → Ok (W.try_ (.tuple a) s) (Failed F W z true r) (Import F W load z want r (.one a))) ∧
  (z.first = none ∨ isTuple z.rootAttr = false → (z.rootAttr = none → Import F W load z want r .none_ s) ∧ ∀ a, z.rootAttr = some a → Import F W load z want r (.attr a) s)
def ResolveSays (load : Load O S) (z : Lz O) (want : Bool) (s : St O S) (r : (Option (Obj O) × Option (Obj O)) × St O S) : Prop :=
  let null (s : St O S) : Prop := r = ((none, none), s)
  (F.isResolving z s ≠ 0 → Then (F.name W z s) null fun n s => let t := u "cannot import name " ++ W.reprStr n ++ u " (most likely due to a circular import)"
    Ok (W.try_ (.str t) s) null fun s => null (W.eff (.cycleError t z.rootName) s)) ∧
  (F.isResolving z s = 0 → Ok (W.try_ (.enter (u " while resolving a lazy import")) s) null fun s =>
    (s.resolving ≠ none → Run F W load z want r s) ∧ (s.resolving = none → Ok (W.try_ .newSet s) (Failed F W z false r) fun s => Run F W load z want r { s with resolving := some [] }))
/-- The lazy imports for the parts of a name behind its first '.', one on the other -/
def Chain (n : Str) (null : St O S → Prop) (k : Lz O → St O S → Prop) : List (Nat × Nat) → Lz O → St O S → Prop
  | [], z, s => k z s
  | (a, b) :: l, z, s => Ok (W.try_ (.find n) s) null fun s => Ok (W.try_ (.str ((n.take b).drop a)) s) null fun s =>
      ∀ c, F.new W none none (some (.lazy z)) (.attr (.str ((n.take b).drop a))) s = some c → Then c null (Chain n null k l)
/-- One round of _PyLazyImport_LoadChild(), with the code and the offset of the declaration -/
def Child1 (load : Load O S) (b : O) (c : Option O) (f : Int) (n : Str) (s : St O S) (k : Option (Obj O) → St O S → Prop) : Prop :=
  ∀ z, F.new W none (some b) (some (.str n)) .null s = some z → Ok (W.try_ (.find n) z.2) (k none) fun s => (z.1 = none → k none s) ∧ ∀ z', z.1 = some z' → Chain F W n (k none) (fun z s => k (load (z.at c f) s).1 (load (z.at c f) s).2) (parts n) z' s
def ChildSays (load : Load O S) (b : O) (src : Str) (c : Option O) (f : Int) (n : Str) (s : St O S) (r : R O S (Obj O)) : Prop := Child1 F W load b c f n s fun o s =>
  (o = none → r = (none, s)) ∧ ∀ x, o = some x → (W.isModule x s.out = false ∨ src = n → r = (some x, s)) ∧ (W.isModule x s.out = true → src ≠ n → let p := W.num (.contains (W.dict x) (u "__path__")) s
    (p.1 ≠ 0 → r = (some x, p.2)) ∧ (p.1 = 0 → Child1 F W load b c f src p.2 fun o s => r = (o, s)))
def ReplaceSays (z : Lz O) (name : Str) (space : O) (child value : Obj O) (s : St O S) (r : Int × St O S) : Prop :=
  let is (i : Int) (s : St O S) : Prop := r = (i, s)
  (z.first = none → is 0 s) ∧ (z.first ≠ none → Ok (W.try_ (.find z.rootName) s) (is (-1)) fun s => (46 ∉ z.rootName → is 0 s) ∧
    ∀ parent last, z.rootName = parent ++ 46 :: last → 46 ∉ last → (last.length ≠ name.length → is 0 s) ∧ (last.length = name.length → Ok (W.try_ (.tail z.rootName) s) (is (-1)) fun s =>
      (last ≠ name → is 0 s) ∧ (last = name → Ok (W.try_ (.str parent) s) (is (-1)) fun s => (W.modules s.out = none → is 0 s) ∧ ∀ ms, W.modules s.out = some ms → Look (W.get (.item ms parent) s) (is (-1)) (is 0) fun p s =>
        (W.isModule p s.out = true ∧ W.dict p = space → r = W.num (.replaceIf space name child value) s) ∧ (¬(W.isModule p s.out = true ∧ W.dict p = space) → is 1 s))))
def ReifySays (load : Load O S) (z : Lz O) (name : Str) (space : O) (s : St O S) (r : R O S (Obj O)) : Prop :=
  let v := F.resolve W load z true s
  (v.1.1 = none → r = (none, v.2)) ∧ ∀ x, v.1.1 = some x → let ends (c : Int × St O S) : Prop := (c.1 < 0 → r = (none, c.2)) ∧ (0 ≤ c.1 → r = (some x, c.2))
    (W.space space = .readOnly → r = (some x, v.2)) ∧
    (W.space space = .dict → let c := W.num (.replaceIf space name (.lazy z) x) v.2
      (c.1 ≠ 0 ∨ v.1.2 = none → ends c) ∧ ∀ m, c.1 = 0 → v.1.2 = some m → ends (F.replace W z name space m x c.2)) ∧
    (W.space space = .mapping → Look (W.get (.item space name) v.2) (fun s => r = (none, s)) (fun s => r = (some x, s)) fun c s => (c = .lazy z → ends (W.num (.setItem space name x) s)) ∧ (c ≠ .lazy z → r = (some x, s)))
end

structure Law (F : Fns) : Prop where
  new : ∀ {O S : Type} [DecidableEq O] (W : World O S) frame builtins name fromlist s, NewSays W frame builtins name fromlist s (F.new W frame builtins name fromlist s)
  loaded : ∀ {O S : Type} [DecidableEq O] (W : World O S) name attr s, LoadedSays W name attr s (F.loaded W name attr s)
  lazyFrom : ∀ {O S : Type} [DecidableEq O] (W : World O S) frame z name s, LazyFromSays F W frame z name s (F.lazyFrom W frame z name s)
  path : ∀ {O S : Type} [DecidableEq O] (W : World O S) z s, PathSays F W z s (F.path W z s)
  name : ∀ {O S : Type} [DecidableEq O] (W : World O S) z s, NameSays F W z s (F.name W z s)
  repr : ∀ {O S : Type} [DecidableEq O] (W : World O S) z s, Then (F.name W z s) (fun u => F.repr W z s = (none, u)) fun n v => Makes W (u "<lazy_import '" ++ n ++ u "'>") v (F.repr W z s)
  getattro : ∀ {O S : Type} [DecidableEq O] (W : World O S) z name s, Then (W.call (.generic z name) s) (fun v => (v.exc ≠ none → F.getattro W z name s = (none, v)) ∧ (v.exc = none → Then (F.name W z v) (fun v => F.getattro W z name s = (none, v)) fun n v =>
    Then (W.repr name v) (fun v => F.getattro W z name s = (none, v)) fun q v => F.getattro W z name s = (none, W.eff (.error .attributeError (u "cannot access attribute " ++ q ++ u " on unresolved lazy import " ++ W.reprStr n)) v))) fun x v => F.getattro W z name s = (some x, v)
  isResolving : ∀ {O S : Type} (z : Lz O) (s : St O S), ((∃ l, s.resolving = some l ∧ z.id ∈ l) → F.isResolving z s = 1) ∧ ((∀ l, s.resolving = some l → z.id ∉ l) → F.isResolving z s = 0)
  isActive : ∀ {O S : Type} (z : Lz O) (s : St O S), (s.active z.id = true → F.isActive z s = 1) ∧ (s.active z.id = false → F.isActive z s = 0)
  result : ∀ {O S : Type} (load : Load O S) (s : St O S), F.result load none s = (none, s) ∧ (∀ z, F.result load (some (.lazy z)) s = load z s) ∧ ∀ o, (∀ z, o ≠ .lazy z) → F.result load (some o) s = (some o, s)
  replay : ∀ {O S : Type} [DecidableEq O] (W : World O S) load mod s, (∀ i b n a c f, F.replay W load mod (.root i b n a c f) s = (some mod, s)) ∧
    ∀ i z a c f, let r := F.replay W load mod (.proj i z a c f) s
      Ok (W.try_ (.enter (u " while resolving a lazy import")) s) (fun s => r = (none, s)) fun s => Then (F.replay W load mod z s) (fun s => r = (none, W.eff .leave s)) fun o s => r = F.result load (W.call (.importFrom o a) (W.eff .leave s)).1 (W.call (.importFrom o a) (W.eff .leave s)).2
  cause : ∀ {O S : Type} [DecidableEq O] (W : World O S) z s, CauseSays F W z s (F.cause W z s)
  resolve : ∀ {O S : Type} [DecidableEq O] (W : World O S) load z want s, ResolveSays F W load z want s (F.resolve W load z want s)
  /-- The function calls itself for a lazy import that an import gives: n bounds how deep, and `deep` is any answer behind this bound. -/
  load : ∀ {O S : Type} [DecidableEq O] (W : World O S) deep z s, F.load W deep 0 z s = deep z s ∧ ∀ n, F.load W deep (n + 1) z s = ((F.resolve W (F.load W deep n) z false s).1.1, (F.resolve W (F.load W deep n) z false s).2)
  method : ∀ {O S : Type} (load : Load O S) z args s, F.method load z args s = load z s
  child : ∀ {O S : Type} [DecidableEq O] (W : World O S) load b src c f n s, ChildSays F W load b src c f n s (F.child W load b src c f n s)
  replace : ∀ {O S : Type} [DecidableEq O] (W : World O S) z name space child value s, ReplaceSays W z name space child value s (F.replace W z name space child value s)
  reify : ∀ {O S : Type} [DecidableEq O] (W : World O S) load z name space s, ReifySays F W load z name space s (F.reify W load z name space s)
end PyLean.CoreLibs.Lzo
