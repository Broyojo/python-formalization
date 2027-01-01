import PyLean.CoreLibs.Lzo.Proofs

/-! A small world for the laws of Lzo, ordinary calls in it, and functions that the laws refute. Objects are numbers: 1 is sys.modules, 2 the builtins, 3 the globals of the running code, 4 a namespace, 40 the import function, 50 to 59 modules with dicts 150 to 159, 60 what a module gives for a name, 80 a code object, 81 and more exceptions; 95 is one that is no Exception. -/

namespace PyLean.CoreLibs.Lzo

structure Say where
  call : Nat
  args : List Int := []
  texts : List Str := []
  deriving DecidableEq
/-- The calls, and the names that the namespace 4 has -/
structure Sm where
  log : List Say := []
  space : List (Str × Obj Nat) := []
  deriving DecidableEq
structure Plan where
  /-- the calls that fail, and the exception of them -/
  fails : List Nat := []
  exc : Nat := 90
  /-- the modules in sys.modules, and another object for them after the look at the spec -/
  there : List Str := []
  flip : Bool := false
  initializing : Bool := false
  name : Str := []
  /-- what an import gives, and what a name of a module -/
  gives : Obj Nat := .other 50
  value : Obj Nat := .other 60
  /-- this is a package -/
  package : Bool := true
  standard : Bool := true
  chained : Bool := false
  notes : Bool := false
  quiet : Bool := true
  space : Space := .dict
def add (k : Nat) (a : List Int) (t : List Str) (s : St Nat Sm) : St Nat Sm := { s with out := { s.out with log := s.out.log ++ [⟨k, a, t⟩] } }
def no : Obj Nat → Int | .other n => n | .lazy z => 1000 + z.id | .str _ => 2000
def tx : Obj Nat → List Str | .str t => [t] | _ => []
def put (k : Str) (v : Obj Nat) (l : List (Str × Obj Nat)) : List (Str × Obj Nat) := l.map fun p => if p.1 = k then (k, v) else p
def W0 (p : Plan := {}) : World Nat Sm :=
  let bad (k : Nat) : Bool := decide (k ∈ p.fails)
  let fail (k : Nat) (a : List Int) (t : List Str) (s : St Nat Sm) : St Nat Sm := let s := add k a t s; if bad k then { s with exc := some p.exc } else s
  let yes (k : Nat) (a : List Int) (t : List Str) (s : St Nat Sm) : Bool × St Nat Sm := (!bad k, fail k a t s)
  let give (k : Nat) (a : List Int) (t : List Str) (x : Obj Nat) (s : St Nat Sm) : Option (Obj Nat) × St Nat Sm := (if bad k then none else some x, fail k a t s)
  let look (k : Nat) (a : List Int) (t : List Str) (x : Got (Obj Nat)) (s : St Nat Sm) : Got (Obj Nat) × St Nat Sm := (if bad k then .bad else x, fail k a t s)
  let num (k : Nat) (a : List Int) (t : List Str) (x : Int) (s : St Nat Sm) : Int × St Nat Sm := (if bad k then -1 else x, fail k a t s)
  { try_ := fun c => match c with
      | .str t => yes 1 [] [t]
      | .find t => yes 2 [] [t]
      | .utf8 t => yes 3 [] [t]
      | .enter t => yes 4 [] [t]
      | .newSet => yes 5 [] []
      | .setAdd i => yes 6 [i] []
      | .discard i => yes 7 [i] []
      | .tuple t => yes 8 [] [t]
      | .tail t => yes 9 [] [t]
    call := fun c s => match c with
      | .generic z n => if p.quiet then (none, add 10 [z.id] (tx n) s) else give 10 [z.id, no n] (tx n) (.other 61) s
      | .import_ f g n l => give 11 [no f, (g.getD 0 : Nat)] (n :: match l with | .none_ => [] | .attr (.str t) => [t] | .attr (.tuple o k) => [[o, k]] | .one t => [[0], t]) p.gives s
      | .importFrom o n => give 12 [no o] [n] p.value s
      | .importError m => give 13 [] [m] (.other 91) s
    get := fun c s => match c with
      | .item d k => look 14 [d] [k] (if d = 1 then (if k ∈ p.there then .found (.other (if p.flip && s.out.log.any (·.call = 17) then 52 else 51)) else .missing) else if k = u "__import__" then .found (.other 40) else match s.out.space.lookup k with | some v => .found v | none => .missing) s
      | .dictItem d k => look 15 [d] [k] (.found (if k = u "__name__" then .str p.name else p.value)) s
      | .attr o k => look 16 [no o] [k] (if p.notes then .found (.other 70) else .missing) s
    num := fun c s => match c with
      | .isInitializing o => num 17 [(o.map no).getD 0] [] (if p.initializing then 1 else 0) s
      | .contains d k => num 18 [d] [k] (if p.package then 1 else 0) s
      | .notesContain n t => num 19 [no n] [t] 1 s
      | .clearSub n => num 20 [] [n] 0 s
      | .discardLazy n => num 21 [] [n] 0 s
      | .replaceIf d k a b =>
        let r := num 22 [d, no a, no b] [k] (if s.out.space.lookup k = some a then 1 else 0) s
        (r.1, if r.1 = 1 then { r.2 with out := { r.2.out with space := put k b r.2.out.space } } else r.2)
      | .setItem d k v => let r := num 23 [d, no v] [k] 0 s; (r.1, { r.2 with out := { r.2.out with space := put k v r.2.out.space } })
    eff := fun c s => match c with
      | .error c t => { add 24 [] [t] s with exc := some (match c with | .typeError => 81 | .attributeError => 82 | .importError => 83) }
      | .cycleError m n => { add 25 [] [m, n] s with exc := some 84 }
      | .note e t => add 26 [e] [t] s
      | .traceback a b l => add 27 [l] [a, b] s
      | .setCause e c => add 28 [e, (c.getD 0 : Nat)] [] s
      | .leave => add 29 [] [] s
    new := fun s => (if bad 30 then none else some 70, fail 30 [] [] s)
    repr := fun o s => (if bad 31 then none else some (u "'" ++ (tx o).flatten ++ u "'"), fail 31 [no o] (tx o) s)
    reprStr := fun t => u "'" ++ t ++ u "'"
    isException := fun e => decide (e ≠ 95)
    chained := fun _ _ => p.chained
    isModule := fun o _ => decide (50 ≤ no o ∧ no o < 60)
    isExactModule := fun o _ => decide (50 ≤ no o ∧ no o < 60)
    dict := fun o => (no o).toNat + 100
    textOf := fun _ => none
    modules := fun _ => some 1
    interpBuiltins := fun _ => 2
    globals := fun _ => some 3
    isDefault := fun o _ => p.standard && decide (o = .other 40)
    space := fun _ => p.space
    fileOf := fun _ => u "f.py"
    funcOf := fun _ => u "g"
    line := fun c i => c + i }
def s0 (e : Option Nat := none) (r : Option (List Nat) := none) (l : List (Str × Obj Nat) := []) : St Nat Sm := ⟨e, r, fun _ => false, false, ⟨[], l⟩⟩
structure Seen where
  exc : Option Nat
  resolving : Option (List Nat)
  active : List Bool
  hasSub : Bool
  out : Sm
  deriving DecidableEq
def sees (s : St Nat Sm) : Seen := ⟨s.exc, s.resolving, [0, 1, 2, 70].map s.active, s.hasSub, s.out⟩
def see {A : Type} (x : A × St Nat Sm) : A × Seen := (x.1, sees x.2)
def seeO {A : Type} (x : Option (A × St Nat Sm)) : Option (A × Seen) := x.map see
def deep : Load Nat Sm := fun _ s => (none, s)
/-- `import a.b`; `from a import b, c`; `b` and `c` of this; `c.d`, `from x import y` -/
def zab : Lz Nat := .root 0 2 (u "a.b") none (some 80) 3
def zfrom : Lz Nat := .root 1 2 (u "a") (some (.tuple 30 2)) (some 80) 3
def zb : Lz Nat := .proj 2 zfrom (u "b") (some 80) 3
def zc : Lz Nat := .proj 3 zb (u "c") none (-1)
def zsub : Lz Nat := .proj 4 (.root 5 2 (u "a.b") (some (.tuple 30 2)) none (-1)) (u "c") none (-1)
def ld (p : Plan) : Load Nat Sm := load_ (W0 p) deep 3
def calls (s : St Nat Sm) : List Nat := s.out.log.map (·.call)
def text (s : St Nat Sm) (k : Nat) : List (List Str) := (s.out.log.filter (·.call = k)).map (·.texts)

/-- Ordinary use. The text of a lazy import. `import a.b` in a namespace: while nothing of it is there, only a is imported, and the name then has it, where it had the lazy import. `from a import b, c`: the import for b asks for b only, and the name gets what a has for b. An import that fails: the name keeps the lazy import, the exception gets its cause, the set of the thread is empty again, and the next use imports again, which then works. An import that gives the same lazy import: an ImportCycleError, with its cause. A lazy import that is given by an import is resolved too. -/
theorem lazy_use :
    (repr_ (W0) zab (s0)).1 = some (u "<lazy_import 'a.b'>") ∧ (repr_ (W0) zfrom (s0)).1 = some (u "<lazy_import 'a...'>") ∧ (repr_ (W0) zc (s0)).1 = some (u "<lazy_import 'a.b.c'>") ∧
    (let r := reify_ (W0) (ld {}) zab (u "a") 4 (s0 none none [(u "a", .lazy zab)]); (r.1, r.2.exc, r.2.out.space, text r.2 11) = (some (.other 50), none, [(u "a", .other 50)], [[u "a"]])) ∧
    (let r := reify_ (W0) (ld {}) zb (u "b") 4 (s0 none none [(u "b", .lazy zb), (u "c", .lazy zc)]); (r.1, r.2.exc, r.2.out.space) = (some (.other 60), none, [(u "b", .other 60), (u "c", .lazy zc)]) ∧ (text r.2 11, text r.2 12) = ([[u "a", [0], u "b"]], [[u "b"]])) ∧
    (let r := reify_ (W0 { fails := [11] }) (ld { fails := [11] }) zab (u "a") 4 (s0 none none [(u "a", .lazy zab)]);
      (r.1, r.2.exc, r.2.resolving) = (none, some 90, some []) ∧ (r.2.out.space, text r.2 13) = ([(u "a", .lazy zab)], [[u "lazy import of 'a.b' raised an exception during resolution"]]) ∧
      (let r := reify_ (W0) (ld {}) zab (u "a") 4 { r.2 with exc := none }; (r.1, r.2.exc, r.2.out.space) = (some (.other 50), none, [(u "a", .other 50)]))) ∧
    (let r := resolve_ (W0 { gives := .lazy zfrom }) (ld { gives := .lazy zfrom }) zfrom false (s0); (r.1.1, r.2.exc, r.2.resolving) = (none, some 84, some []) ∧ (text r.2 25, text r.2 13) = ([[u "cannot import name 'a...' (most likely due to a circular import)", u "a"]], [[u "lazy import of 'a...' raised an exception during resolution"]])) ∧
    (let r := load_ (W0 { value := .other 60, gives := .other 50 }) deep 3 zc (s0); (r.1, text r.2 12) = (some (.other 60), [[u "b"], [u "c"]])) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> decide +kernel

/-! ### _PyLazyImport_New(): the code of the frame is lost; lz_active stays; the two texts the other way round; the fromlist is looked at first; the fromlist is lost; a name that is a str of a subclass is refused; a fromlist that is one is taken for NULL -/
theorem new_wrong1 : ¬Law { fns with new := fun W _ => new_ W none } := fun q => absurd (congrArg seeO (new_det q (W0) (some (80, 3)) (some 2) (some (.str (u "a"))) .null (s0) (by decide +kernel))) (by decide +kernel)
theorem new_wrong2 : ¬Law { fns with new := fun W f b n l s => (new_ W f b n l s).map fun r => (r.1, { r.2 with active := s.active }) } := fun q => absurd (congrArg seeO (new_det q (W0) (some (80, 3)) (some 2) (some (.str (u "a"))) .null { s0 with active := fun _ => true } (by decide +kernel))) (by decide +kernel)
theorem new_wrong3 : ¬Law { fns with new := fun W => new_ { W with eff := fun e => W.eff (match e with | .error c t => .error c (if t = u "expected str or lazy_import for name" then u "lazy_import: fromlist must be None, a string, or a tuple" else u "expected str or lazy_import for name") | e => e) } } := fun q => absurd (congrArg seeO (new_det q (W0) none (some 2) none .null (s0) (by decide +kernel))) (by decide +kernel)
theorem new_wrong4 : ¬Law { fns with new := fun W f b n l => new_ W f b (if listed W l = none then some (.str []) else n) l } := fun q => absurd (congrArg seeO (new_det q (W0) none (some 2) (some (.other 7)) (.other (.other 7)) (s0) (by decide +kernel))) (by decide +kernel)
theorem new_wrong5 : ¬Law { fns with new := fun W f b n l => new_ W f b n (match n, l with | some (.str _), .attr _ => .null | _, l => l) } := fun q => absurd (congrArg seeO (new_det q (W0) none (some 2) (some (.str (u "a"))) (.attr (.tuple 30 2)) (s0) (by decide +kernel))) (by decide +kernel)
/-- A world where the object 7 is a str "pq" of a subclass -/
def W7 : World Nat Sm := { W0 with textOf := fun o => if o = 7 then some (u "pq") else none }
theorem new_subclass : new_ W7 none (some 2) (some (.other 7)) (.other (.other 7)) s0 = new_ W7 none (some 2) (some (.str (u "pq"))) (.attr (.str (u "pq"))) s0 := rfl
theorem new_wrong6 : ¬Law { fns with new := fun W => new_ { W with textOf := fun _ => none } } := fun q => absurd (congrArg seeO (new_det q W7 none (some 2) (some (.other 7)) .null (s0) (by decide +kernel))) (by decide +kernel)
theorem new_wrong7 : ¬Law { fns with new := fun W f b n l => new_ W f b n (match l with | .other x => (match strOf W x with | some _ => .null | none => l) | l => l) } := fun q => absurd (congrArg seeO (new_det q W7 none (some 2) (some (.str (u "a"))) (.other (.other 7)) (s0) (by decide +kernel))) (by decide +kernel)
/-! ### lazy_import_get_loaded_attr(): a module that is being initialized counts; the second look is not compared; every exception is cleared; none is; a lazy import is given too -/
theorem loaded_wrong1 : ¬Law { fns with loaded := fun W => loaded_ { W with num := fun c s => (0, (W.num c s).2) } } := fun q => absurd (congrArg see (loaded_det q (W0 { there := [u "a"], initializing := true }) (u "a") (u "b") (s0))) (by decide +kernel)
theorem loaded_wrong2 : ¬Law { fns with loaded := fun W n a s => loaded_ { W with get := fun c t => match c with | .item .. => ((W.get c s).1, (W.get c t).2) | c => W.get c t } n a s } := fun q => absurd (congrArg see (loaded_det q (W0 { there := [u "a"], flip := true }) (u "a") (u "b") (s0))) (by decide +kernel)
theorem loaded_wrong3 : ¬Law { fns with loaded := fun W => loaded_ { W with isException := fun _ => true } } := fun q => absurd (congrArg see (loaded_det q (W0 { fails := [14], exc := 95 }) (u "a") (u "b") (s0))) (by decide +kernel)
theorem loaded_wrong4 : ¬Law { fns with loaded := fun W => loaded_ { W with isException := fun _ => false } } := fun q => absurd (congrArg see (loaded_det q (W0 { fails := [14] }) (u "a") (u "b") (s0))) (by decide +kernel)
theorem loaded_wrong5 : ¬Law { fns with loaded := fun W => loaded_ { W with get := fun c s => match W.get c s with | (.found (.lazy z), s) => (.found (.str z.rootName), s) | r => r } } := fun q => absurd (congrArg see (loaded_det q (W0 { there := [u "a"], value := .lazy zab }) (u "a") (u "b") (s0))) (by decide +kernel)
/-! ### _PyEval_LazyImportFrom(): what is there is not looked for; an exception of this look is cleared; the code of the frame is lost; a projection looks too -/
theorem lazyFrom_wrong1 : ¬Law { fns with lazyFrom := fun W f z n s => (new_ W f none (some (.lazy z)) (.attr (.str n)) s).map fun r => (r.1.map .lazy, r.2) } := fun q => absurd (congrArg seeO (lazyFrom_det q (W0 { there := [u "a"] }) none zfrom (u "b") (s0))) (by decide +kernel)
theorem lazyFrom_wrong2 : ¬Law { fns with lazyFrom := fun W => lazyFrom_ { W with isException := fun _ => true } } := fun q => absurd (congrArg seeO (lazyFrom_det q (W0 { fails := [14], exc := 95 }) none zfrom (u "b") (s0))) (by decide +kernel)
theorem lazyFrom_wrong3 : ¬Law { fns with lazyFrom := fun W _ => lazyFrom_ W none } := fun q => absurd (congrArg seeO (lazyFrom_det q (W0) (some (80, 3)) zfrom (u "b") (s0))) (by decide +kernel)
theorem lazyFrom_wrong4 : ¬Law { fns with lazyFrom := fun W f z n s => match loaded_ W z.rootName n s with | (some o, s) => some (some o, s) | (none, s) => lazyFrom_ W f z n s } := fun q => absurd (congrArg seeO (lazyFrom_det q (W0 { there := [u "a"] }) none zb (u "c") (s0))) (by decide +kernel)
/-! ### lazy_import_path(): the recursion is not left; the whole name of a root without a fromlist; the first package also with a fromlist; the text of the recursion -/
theorem path_wrong1 : ¬Law { fns with path := fun W => path_ { W with eff := fun _ s => s } } := fun q => absurd (congrArg see (path_det q (W0) zb (s0))) (by decide +kernel)
theorem path_wrong2 : ¬Law { fns with path := fun W z s => match z with | .root _ _ n _ _ _ => (some n, s) | z => path_ W z s } := fun q => absurd (congrArg see (path_det q (W0) zab (s0))) (by decide +kernel)
theorem path_wrong3 : ¬Law { fns with path := fun W z => path_ W (match z with | .root i b n _ c f => .root i b n none c f | z => z) } := fun q => absurd (congrArg see (path_det q (W0) (.root 0 2 (u "a.b") (some (.tuple 30 1)) none 0) (s0))) (by decide +kernel)
theorem path_wrong4 : ¬Law { fns with path := fun W => path_ { W with try_ := fun c => match c with | .enter _ => W.try_ (.enter (u " while resolving a lazy import")) | c => W.try_ c } } := fun q => absurd (congrArg see (path_det q (W0) zb (s0))) (by decide +kernel)
/-! ### lazy_import_name(): without "..."; always with it; the first package only -/
theorem name_wrong1 : ¬Law { fns with name := fun W z s => match z with | .root _ _ n _ _ _ => (some n, s) | z => name_ W z s } := fun q => absurd (congrArg see (name_det q (W0) zfrom (s0))) (by decide +kernel)
theorem name_wrong2 : ¬Law { fns with name := fun W z s => match z with | .root _ _ n _ _ _ => mk W (n ++ u "...") s | z => name_ W z s } := fun q => absurd (congrArg see (name_det q (W0) zab (s0))) (by decide +kernel)
theorem name_wrong3 : ¬Law { fns with name := path_ } := fun q => absurd (congrArg see (name_det q (W0) zab (s0))) (by decide +kernel)
/-! ### lazy_import_repr(): the path in place of the name; another text; the name alone -/
theorem repr_wrong1 : ¬Law { fns with repr := fun W z s => match path_ W z s with | (none, s) => (none, s) | (some n, s) => mk W (u "<lazy_import '" ++ n ++ u "'>") s } := fun q => absurd (congrArg see (repr_det q (W0) zab (s0))) (by decide +kernel)
theorem repr_wrong2 : ¬Law { fns with repr := fun W z s => match name_ W z s with | (none, s) => (none, s) | (some n, s) => mk W (u "<lazy import '" ++ n ++ u "'>") s } := fun q => absurd (congrArg see (repr_det q (W0) zab (s0))) (by decide +kernel)
theorem repr_wrong3 : ¬Law { fns with repr := name_ } := fun q => absurd (congrArg see (repr_det q (W0) zab (s0))) (by decide +kernel)
/-! ### lazy_import_getattro(): an exception of the look is replaced; the two names the other way round; an ImportError; what is found is not given -/
theorem getattro_wrong1 : ¬Law { fns with getattro := fun W => getattro_ { W with call := fun c s => match W.call c s with | (none, s) => (none, { s with exc := none }) | r => r } } := fun q => absurd (congrArg see (getattro_det q (W0 { quiet := false, fails := [10] }) zab (.str (u "x")) (s0))) (by decide +kernel)
theorem getattro_wrong2 : ¬Law { fns with getattro := fun W z n => getattro_ { W with repr := fun _ s => (some (W.reprStr z.rootName), (W.repr n s).2), reprStr := fun _ => u "'x'" } z n } := fun q => absurd (congrArg see (getattro_det q (W0) zab (.str (u "x")) (s0))) (by decide +kernel)
theorem getattro_wrong3 : ¬Law { fns with getattro := fun W => getattro_ { W with eff := fun c => match c with | .error _ t => W.eff (.error .importError t) | c => W.eff c } } := fun q => absurd (congrArg see (getattro_det q (W0) zab (.str (u "x")) (s0))) (by decide +kernel)
theorem getattro_wrong4 : ¬Law { fns with getattro := fun W => getattro_ { W with call := fun c s => (none, (W.call c s).2) } } := fun q => absurd (congrArg see (getattro_det q (W0 { quiet := false }) zab (.str (u "x")) (s0))) (by decide +kernel)
/-! ### _PyLazyImport_IsResolving(): always 0; 1 for every set; lz_active -/
theorem isResolving_wrong1 : ¬Law { fns with isResolving := fun _ _ => 0 } := fun q => absurd (isResolving_det q zab (s0 none (some [0]))) (by decide +kernel)
theorem isResolving_wrong2 : ¬Law { fns with isResolving := fun _ s => if s.resolving.isSome then 1 else 0 } := fun q => absurd (isResolving_det q zab (s0 none (some [5]))) (by decide +kernel)
theorem isResolving_wrong3 : ¬Law { fns with isResolving := isActive_ } := fun q => absurd (isResolving_det q zab (s0 none (some [0]))) (by decide +kernel)
/-! ### _PyLazyImport_IsActive(): always 0; the set of the thread; has_lazy_submodules -/
theorem isActive_wrong1 : ¬Law { fns with isActive := fun _ _ => 0 } := fun q => absurd (isActive_det q zab { s0 with active := fun _ => true }) (by decide +kernel)
theorem isActive_wrong2 : ¬Law { fns with isActive := isResolving_ } := fun q => absurd (isActive_det q zab (s0 none (some [0]))) (by decide +kernel)
theorem isActive_wrong3 : ¬Law { fns with isActive := fun _ s => if s.hasSub then 1 else 0 } := fun q => absurd (isActive_det q zab { s0 with hasSub := true }) (by decide +kernel)
/-! ### lazy_import_resolve_result(): a lazy import stays; NULL for it; another object is lost -/
theorem result_wrong1 : ¬Law { fns with result := fun _ o s => (o, s) } := fun q => absurd (congrArg see (result_det q (ld {}) (some (.lazy zfrom)) (s0))) (by decide +kernel)
theorem result_wrong2 : ¬Law { fns with result := fun _ o s => match o with | some (.lazy _) => (none, s) | o => (o, s) } := fun q => absurd (congrArg see (result_det q (ld {}) (some (.lazy zfrom)) (s0))) (by decide +kernel)
theorem result_wrong3 : ¬Law { fns with result := fun l o s => match o with | some (.lazy z) => l z s | _ => (none, s) } := fun q => absurd (congrArg see (result_det q (ld {}) (some (.other 60)) (s0))) (by decide +kernel)
/-! ### lazy_import_replay_from(): a lazy import that an attribute gives stays; the recursion is not left; the last name only; the text of the recursion -/
theorem replay_wrong1 : ¬Law { fns with replay := fun W _ => replay_ W fun z s => (some (.lazy z), s) } := fun q => absurd (congrArg see (replay_det q (W0 { value := .lazy zab }) (ld {}) (.other 50) zb (s0))) (by decide +kernel)
theorem replay_wrong2 : ¬Law { fns with replay := fun W => replay_ { W with eff := fun _ s => s } } := fun q => absurd (congrArg see (replay_det q (W0) (ld {}) (.other 50) zb (s0))) (by decide +kernel)
theorem replay_wrong3 : ¬Law { fns with replay := fun W l m z => replay_ W l m (match z with | .proj i _ a c f => .proj i (.root 0 z.builtins [] none none 0) a c f | z => z) } := fun q => absurd (congrArg see (replay_det q (W0) (ld {}) (.other 50) zc (s0))) (by decide +kernel)
theorem replay_wrong4 : ¬Law { fns with replay := fun W => replay_ { W with try_ := fun _ => W.try_ (.enter (u " while getting the name of a lazy import")) } } := fun q => absurd (congrArg see (replay_det q (W0) (ld {}) (.other 50) zb (s0))) (by decide +kernel)
/-! ### lazy_import_add_exception_cause(): a cause although the exception has a chain; a note although it has none; the same note twice; the exception is lost; also without a place in the code; line 0 -/
theorem cause_wrong1 : ¬Law { fns with cause := fun W => cause_ { W with chained := fun _ _ => false } } := fun q => absurd (congrArg sees (cause_det q (W0 { chained := true }) zab (s0 (some 90)))) (by decide +kernel)
theorem cause_wrong2 : ¬Law { fns with cause := fun W => cause_ { W with chained := fun _ _ => true } } := fun q => absurd (congrArg sees (cause_det q (W0) zab (s0 (some 90)))) (by decide +kernel)
theorem cause_wrong3 : ¬Law { fns with cause := fun W => cause_ { W with num := fun c s => (0, (W.num c s).2) } } := fun q => absurd (congrArg sees (cause_det q (W0 { chained := true, notes := true }) zab (s0 (some 90)))) (by decide +kernel)
theorem cause_wrong4 : ¬Law { fns with cause := fun W z s => { cause_ W z s with exc := none } } := fun q => absurd (congrArg sees (cause_det q (W0) zab (s0 (some 90)))) (by decide +kernel)
theorem cause_wrong5 : ¬Law { fns with cause := fun W z => cause_ W (z.at z.code (max 0 z.offset)) } := fun q => absurd (congrArg sees (cause_det q (W0) (zab.at (some 80) (-1)) (s0 (some 90)))) (by decide +kernel)
theorem cause_wrong6 : ¬Law { fns with cause := fun W => cause_ { W with line := fun _ _ => 0 } } := fun q => absurd (congrArg sees (cause_det q (W0) zab (s0 (some 90)))) (by decide +kernel)
/-! ### lazy_import_resolve_impl(): no look for a cycle; z stays in the set; all names of the fromlist; the whole name always; the root is not active; no second import when the first package is no package; the module although it is not asked for; no cause; the name stays in the set of lazy modules -/
theorem resolve_wrong1 : ¬Law { fns with resolve := fun W l z w s => resolve_ W l z w { s with resolving := none } } := fun q => absurd (congrArg see (resolve_det q (W0) (ld {}) zab true (s0 none (some [0])))) (by decide +kernel)
theorem resolve_wrong2 : ¬Law { fns with resolve := fun W l z w s => let r := resolve_ W l z w s; (r.1, { r.2 with resolving := some [z.id] }) } := fun q => absurd (congrArg see (resolve_det q (W0) (ld {}) zab true (s0))) (by decide +kernel)
theorem resolve_wrong3 : ¬Law { fns with resolve := fun W l z => resolve_ { W with call := fun c => match c with | .import_ f g n (.one t) => W.call (.import_ f g n (match z.rootAttr with | some a => .attr a | none => .one t)) | c => W.call c } l z } := fun q => absurd (congrArg see (resolve_det q (W0) (ld {}) zb true (s0))) (by decide +kernel)
theorem resolve_wrong4 : ¬Law { fns with resolve := fun W l z => resolve_ { W with interpBuiltins := fun _ => match z.builtins with | b => if (W.textOf b).isSome then b else W.dict (.other b) } l z } := fun q => absurd (congrArg see (resolve_det q (W0) (ld {}) zab true (s0))) (by decide +kernel)
theorem resolve_wrong5 : ¬Law { fns with resolve := fun W l z w s => let r := resolve_ W l z w s; (r.1, { r.2 with active := s.active }) } := fun q => absurd (congrArg see (resolve_det q (W0) (ld {}) zab true (s0))) (by decide +kernel)
theorem resolve_wrong6 : ¬Law { fns with resolve := fun W => resolve_ { W with num := fun c s => match c with | .contains .. => (1, (W.num c s).2) | c => W.num c s } } := fun q => absurd (congrArg see (resolve_det q (W0 { package := false }) (ld {}) zab true (s0))) (by decide +kernel)
theorem resolve_wrong7 : ¬Law { fns with resolve := fun W l z _ => resolve_ W l z true } := fun q => absurd (congrArg see (resolve_det q (W0) (ld {}) zab false (s0))) (by decide +kernel)
theorem resolve_wrong8 : ¬Law { fns with resolve := fun W l z => resolve_ W l (z.at none (-1)) } := fun q => absurd (congrArg see (resolve_det q (W0 { fails := [11] }) (ld {}) zab true (s0))) (by decide +kernel)
theorem resolve_wrong9 : ¬Law { fns with resolve := fun W => resolve_ { W with num := fun c s => match c with | .discardLazy _ => (0, s) | c => W.num c s } } := fun q => absurd (congrArg see (resolve_det q (W0) (ld {}) zab true (s0))) (by decide +kernel)
/-! ### _PyImport_LoadLazyImportTstate(): a lazy import that an import gives stays; the module in place of the name; the exception is lost -/
theorem load_wrong1 : ¬Law { fns with load := fun W d n => match n with | 0 => d | _ + 1 => fun z s => let r := resolve_ W (fun z s => (some (.lazy z), s)) z false s; (r.1.1, r.2) } := fun q => absurd (congrArg (fun l : Load Nat Sm => see (l zfrom (s0))) (load_det q (W0 { gives := .lazy zab }) deep 3)) (by decide +kernel)
theorem load_wrong2 : ¬Law { fns with load := fun W d n => match n with | 0 => d | n + 1 => fun z s => let r := resolve_ W (load_ W d n) z true s; (r.1.2, r.2) } := fun q => absurd (congrArg (fun l : Load Nat Sm => see (l zb (s0))) (load_det q (W0) deep 3)) (by decide +kernel)
theorem load_wrong3 : ¬Law { fns with load := fun W d n => match n with | 0 => d | n + 1 => fun z s => let r := load_ W d (n + 1) z s; (r.1, { r.2 with exc := none }) } := fun q => absurd (congrArg (fun l : Load Nat Sm => see (l zb (s0))) (load_det q (W0 { fails := [11] }) deep 3)) (by decide +kernel)
/-! ### The method resolve(): always NULL; the import runs twice; the lazy import itself -/
theorem method_wrong1 : ¬Law { fns with method := fun _ _ _ s => (none, s) } := fun q => absurd (congrArg see (method_det q (ld {}) zab none (s0))) (by decide +kernel)
theorem method_wrong2 : ¬Law { fns with method := fun l z _ s => l z (l z s).2 } := fun q => absurd (congrArg see (method_det q (ld {}) zab none (s0))) (by decide +kernel)
theorem method_wrong3 : ¬Law { fns with method := fun _ z _ s => (some (.lazy z), s) } := fun q => absurd (congrArg see (method_det q (ld {}) zab none (s0))) (by decide +kernel)
/-! ### _PyLazyImport_LoadChild(): the name that is asked for only; the name of the declaration only; the place in the code is lost; the second one for a package too; the first part only -/
theorem child_wrong1 : ¬Law { fns with child := fun W l b _ c f n => child_ W l b n c f n } := fun q => absurd (congrArg see (child_det q (W0 { package := false }) (ld {}) 2 (u "a.b") none (-1) (u "a") (s0))) (by decide +kernel)
theorem child_wrong2 : ¬Law { fns with child := fun W l b src c f _ => child_ W l b src c f src } := fun q => absurd (congrArg see (child_det q (W0) (ld {}) 2 (u "a.b") none (-1) (u "a") (s0))) (by decide +kernel)
theorem child_wrong3 : ¬Law { fns with child := fun W l b src _ _ n => child_ W l b src none (-1) n } := fun q => absurd (congrArg see (child_det q (W0 { fails := [11] }) (ld { fails := [11] }) 2 (u "a.b") (some 80) 3 (u "a") (s0))) (by decide +kernel)
theorem child_wrong4 : ¬Law { fns with child := fun W => child_ { W with num := fun c s => (0, (W.num c s).2) } } := fun q => absurd (congrArg see (child_det q (W0 { value := .other 51 }) (ld { value := .other 51 }) 2 (u "a.b") none (-1) (u "a") (s0))) (by decide +kernel)
theorem child_wrong5 : ¬Law { fns with child := fun W l b src c f n => child_ W l b src c f (top n) } := fun q => absurd (congrArg see (child_det q (W0) (ld {}) 2 (u "a.b") none (-1) (u "a.b") (s0))) (by decide +kernel)
/-! ### lazy_import_replace_child(): every namespace is the one of the parent; the whole name is compared; 0 for another namespace; the child and the value the other way round -/
theorem replace_wrong1 : ¬Law { fns with replace := fun W z n d => replace_ { W with dict := fun _ => d } z n d } := fun q => absurd (congrArg see (replace_det q (W0 { there := [u "a"] }) zsub (u "b") 4 (.other 50) (.other 60) (s0))) (by decide +kernel)
theorem replace_wrong2 : ¬Law { fns with replace := fun W z n d c v s => if z.rootName = n then replace_ W z n d c v s else (0, s) } := fun q => absurd (congrArg see (replace_det q (W0 { there := [u "a"] }) zsub (u "b") 151 (.other 50) (.other 60) (s0))) (by decide +kernel)
theorem replace_wrong3 : ¬Law { fns with replace := fun W z n d c v s => let r := replace_ W z n d c v s; (if r.1 = 1 then 0 else r.1, r.2) } := fun q => absurd (congrArg see (replace_det q (W0 { there := [u "a"] }) zsub (u "b") 4 (.other 50) (.other 60) (s0))) (by decide +kernel)
theorem replace_wrong4 : ¬Law { fns with replace := fun W z n d c v => replace_ W z n d v c } := fun q => absurd (congrArg see (replace_det q (W0 { there := [u "a"] }) zsub (u "b") 151 (.other 50) (.other 60) (s0))) (by decide +kernel)
/-! ### _PyLazyImport_Reify(): the submodule that the import put in the namespace stays there; the name is written although it has another value; a failure to write is not seen; a mapping is written without a look; the name is not written -/
theorem reify_wrong1 : ¬Law { fns with reify := fun W l z n d => reify_ { W with isModule := fun _ _ => false } l z n d } := fun q => absurd (congrArg see (reify_det q (W0 { there := [u "a"] }) (ld {}) zsub (u "b") 151 (s0 none none [(u "b", .other 50)]))) (by decide +kernel)
theorem reify_wrong2 : ¬Law { fns with reify := fun W => reify_ { W with num := fun c => match c with | .replaceIf d k _ v => W.num (.setItem d k v) | c => W.num c } } := fun q => absurd (congrArg see (reify_det q (W0) (ld {}) zab (u "a") 4 (s0 none none [(u "a", .other 7)]))) (by decide +kernel)
theorem reify_wrong3 : ¬Law { fns with reify := fun W => reify_ { W with num := fun c s => match c with | .replaceIf .. => (1, (W.num c s).2) | c => W.num c s } } := fun q => absurd (congrArg see (reify_det q (W0 { fails := [22] }) (ld {}) zab (u "a") 4 (s0))) (by decide +kernel)
theorem reify_wrong4 : ¬Law { fns with reify := fun W l z n d => reify_ { W with get := fun c s => match c with | .item e k => if e = d ∧ k = n then (.found (.lazy z), (W.get c s).2) else W.get c s | c => W.get c s } l z n d } := fun q => absurd (congrArg see (reify_det q (W0 { space := .mapping }) (ld {}) zab (u "a") 4 (s0 none none [(u "a", .other 7)]))) (by decide +kernel)
theorem reify_wrong5 : ¬Law { fns with reify := fun W => reify_ { W with space := fun _ => .readOnly } } := fun q => absurd (congrArg see (reify_det q (W0) (ld {}) zab (u "a") 4 (s0 none none [(u "a", .lazy zab)]))) (by decide +kernel)
/-- A value comes without an exception: when no exception is set at first, and the calls that _PyLazyImport_LoadChild() makes set none where they work, it gives no value with an exception that is set. This is the rule of the C API, and it fails for the look for `__path__`. -/
def ChildClean : Prop := ∀ {O S : Type} [DecidableEq O] (W : World O S) (load : Load O S) b src c f n s,
  (∀ t s, (W.try_ t s).1 = true → (W.try_ t s).2.exc = s.exc) → (∀ s, (W.new s).1 ≠ none → (W.new s).2.exc = s.exc) → (∀ k s, 0 ≤ (W.num k s).1 → (W.num k s).2.exc = s.exc) → (∀ z s, (load z s).1 ≠ none → (load z s).2.exc = s.exc) →
  s.exc = none → (child_ W load b src c f n s).1 ≠ none → (child_ W load b src c f n s).2.exc = none
/-- A world where every call works, but each look into a dict fails with the exception 90 -/
def Wp : World Nat Sm := { W0 with try_ := fun _ s => (true, s), new := fun s => (some 70, s), num := fun _ s => (-1, { s with exc := some 90 }) }
theorem childClean_refuted : ¬ChildClean := fun h => absurd
  (h Wp (fun _ s => (some (.other 50), s)) 2 (u "a.b") none (-1) (u "a") s0 (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ h => absurd h (show ¬(0 : Int) ≤ -1 by decide)) (fun _ _ _ => rfl) rfl (by decide +kernel)) (by decide +kernel)
end PyLean.CoreLibs.Lzo
