import PyLean.CoreLibs.Iml.Proofs

/-! Functions that the laws of Iml refuse, each with one change: one call in a small world has another answer, or leaves another state, than the law does. -/

namespace PyLean.CoreLibs.Iml.Wrong
open PyLean.CoreLibs.Flp (T cs)
set_option synthInstance.maxSize 1000

deriving instance DecidableEq for St
/-- A str is 1 and its characters; 0 is None, 2 importlib, 3 the import function, 5 and a name the module that is found under it, 6 what a method of importlib gives. -/
abbrev O0 := List Nat
def u (t : T) : O0 := 1 :: t.map Char.toNat
/-- What was called, each with a number, and what it got -/
abbrev S0 := List (Nat × List O0 × List Int)
structure Case where
  /-- the number of the call that fails -/
  bad : Nat := 0
  /-- what import_get_module() gives: the module, None, NULL, or first a module and then NULL -/
  found : Nat := 1
  initializing : Int := 0
  hasPath : Int := 1
  truth : Int := 1
  /-- a method gives None -/
  none : Bool := false
def W0 (c : Case) : World O0 S0 where
  nothing := [0]
  importlib := [2]
  id := u
  call k s :=
    let n : Nat × List O0 × List Int := match k with
      | .method o n l => (20, o :: n :: l, []) | .timeName n => (21, [n], []) | .absName n g l => (22, [n, g.getD [9]], [l]) | .lookup n => (23, [n], []) | .substring o a b => (24, [o], [a, b])
    let t := { s with out := s.out ++ [n] }
    if n.1 = c.bad then (none, { t with exc := some [7, n.1] }) else
    match k with
    | .method _ n _ => (some (if c.none then [0] else 6 :: n), t)
    | .timeName n => (some n, t)
    | .absName n _ l => (some (1 :: if l = 0 then n.tail else 112 :: 46 :: n.tail), t)
    | .lookup n => (if c.found = 0 then none else if c.found = 2 then some [0] else if c.found = 3 ∧ (s.out.any fun x => x.1 == 23) then none else some (5 :: n), t)
    | .substring o _ b => (match o with | 1 :: l => some (1 :: l.take b.toNat) | _ => none, t)
  num k s :=
    let n : Nat × List O0 × List Int := match k with
      | .ensure m n => (30, [m, n], []) | .clearLazy n b => (31, [n], [b]) | .isTrue o => (32, [o], []) | .hasAttr o n => (33, [o, n], [])
    let t := { s with out := s.out ++ [n] }
    if n.1 = c.bad then (-1, { t with exc := some [7, n.1] }) else
    (match k with | .ensure _ _ => c.initializing | .clearLazy _ _ => 1 | .isTrue _ => c.truth | .hasAttr _ _ => c.hasPath, t)
  eff k s := match k with
    | .fputs t => { s with out := s.out ++ [(40, [u t], [])] } | .fprintf f a b w p x => { s with out := s.out ++ [(41, [u f, u p, u x], [a, b, w])] }
    | .loadStart n => { s with out := s.out ++ [(42, [n], [])] } | .loadDone n f => { s with out := s.out ++ [(43, [n], [if f then 1 else 0])] }
    | .error _ t => { s with exc := some (8 :: u t) } | .format _ t o => { s with exc := some (8 :: u t ++ o) } | .trim => { s with out := s.out ++ [(44, [], [])] }
  clock s := (1001 * (s.out.length * s.out.length : Nat), { s with out := s.out ++ [(45, [], [])] })
  startEnabled _ := true
  doneEnabled _ := true
  text o := match o with | 1 :: l => some l | _ => none
  looks _ s := (true, s)
  bytes _ := cs "m"
theorem cuts (c : Case) : Cuts (W0 c) := by
  intro o t n f s v h hc
  dsimp only [W0] at hc
  split at hc
  · cases hc
  · rcases o with _ | ⟨_ | _ | _, l⟩ <;> cases h
    cases hc
    rfl
theorem strs (c : Case) : Strs (W0 c) := by
  intro n g l s a v h
  dsimp only [W0] at h
  split at h
  · cases h
  · cases h
    exact ⟨_, rfl⟩
def s0 (importTime : Int := 0) (lazy : Int := 0) : St O0 S0 := ⟨none, importTime, 1, 3, 5000, some [3], lazy, []⟩
def ab := u (cs "a.b")
/-- Ordinary calls: `import a.b` with both modules there gives a, `from a.b import x` what _handle_fromlist() gives, a name that is not there goes to _find_and_load(). -/
theorem level_use : (level_ (W0 {}) (some ab) none none (some [0]) 0 (s0)).1 = some (5 :: u (cs "a")) ∧ (level_ (W0 {}) (some ab) none none (some [9]) 0 (s0)).1 = some (6 :: u (cs "_handle_fromlist")) ∧
    (level_ (W0 { found := 0 }) (some (u (cs "a"))) none none none 0 (s0)).1 = some (6 :: u (cs "_find_and_load")) ∧ (level_ (W0 {}) (some ab) none none none 1 (s0)).1 = some (5 :: u (cs "p.a")) := by decide +kernel
/-- With -X importtime: the time of the call alone, all of it, the width and the name; then the old sum and this time -/
theorem time_use : (load_ (W0 {}) (u (cs "a")) (s0 1)).2.out.getLast? = some (41, [u (cs "import time: %9ld | %10ld | %*s%s\n"), u [], u (cs "m")], [25, 25, 6]) ∧ (load_ (W0 {}) (u (cs "a")) (s0 1)).2.accumulated = 5000 + 24024 ∧ (load_ (W0 {}) (u (cs "a")) (s0 1)).2.level = 3 := by decide +kernel
theorem refuse {F : Fns} (q : Law F) (c : Case) (n g f : Option O0) (l : Int) (s : St O0 S0) : F.level (W0 c) n g none f l s = level_ (W0 c) n g none f l s := level_det q _ (cuts c) (strs c) n g none f l s
theorem refuseW {F : Fns} (q : Law F) (c : Case) (a f : O0) (n : Option O0) (s : St O0 S0) : F.loadWith (W0 c) a f n s = loadWith_ (W0 c) a f n s := loadWith_det q _ a f n s
theorem refuseL {F : Fns} (q : Law F) (c : Case) (a : O0) (s : St O0 S0) : F.load (W0 c) a s = load_ (W0 c) a s := load_det q _ a s

/-! ### import_find_and_load_with_name(): no import function, the header each time, the time cut and not rounded up, the old sum is lost, the width before the level goes down, not_found is not looked at, nothing is told with -X importtime -/
theorem loadWith_wrong1 : ¬Law { fns with loadWith := fun W a f n s => let r := loadWith_ W a f n { s with importFunc := none }; (r.1, { r.2 with importFunc := s.importFunc }) } := fun q => absurd (refuseW q {} (u (cs "a")) (u (cs "f")) none s0) (by decide +kernel)
theorem loadWith_wrong2 : ¬Law { fns with loadWith := fun W a f n s => let r := loadWith_ W a f n s; (r.1, { r.2 with header := s.header }) } := fun q => absurd (refuseW q {} (u (cs "a")) (u (cs "f")) none (s0 1)) (by decide +kernel)
theorem loadWith_wrong3 : ¬Law { fns with loadWith := fun W => loadWith_ { W with eff := fun k => match k with | .fprintf f a b w p x => W.eff (.fprintf f (a - 1) (b - 1) w p x) | k => W.eff k } } := fun q => absurd (refuseW q {} (u (cs "a")) (u (cs "f")) none (s0 1)) (by decide +kernel)
theorem loadWith_wrong4 : ¬Law { fns with loadWith := fun W a f n s => loadWith_ W a f n { s with accumulated := 0 } } := fun q => absurd (refuseW q {} (u (cs "a")) (u (cs "f")) none (s0 1)) (by decide +kernel)
theorem loadWith_wrong5 : ¬Law { fns with loadWith := fun W => loadWith_ { W with eff := fun k => match k with | .fprintf f a b w p x => W.eff (.fprintf f a b (w + 2) p x) | k => W.eff k } } := fun q => absurd (refuseW q {} (u (cs "a")) (u (cs "f")) none (s0 1)) (by decide +kernel)
theorem loadWith_wrong6 : ¬Law { fns with loadWith := fun W a f _ => loadWith_ W a f none } := fun q => absurd (refuseW q {} (u (cs "a")) (u (cs "f")) (some (6 :: u (cs "f"))) s0) (by decide +kernel)
theorem loadWith_wrong7 : ¬Law { fns with loadWith := fun W a f n s => let r := loadWith_ W a f n { s with importTime := 0 }; (r.1, { r.2 with importTime := s.importTime }) } := fun q => absurd (refuseW q {} (u (cs "a")) (u (cs "f")) none (s0 1)) (by decide +kernel)
/-! ### import_find_and_load(): another function of importlib, None counts as not found, the name of the function is the module -/
theorem load_wrong1 : ¬Law { fns with load := fun W a => loadWith_ W a (W.id (cs "_gcd_import")) none } := fun q => absurd (refuseL q {} (u (cs "a")) s0) (by decide +kernel)
theorem load_wrong2 : ¬Law { fns with load := fun W a => loadWith_ W a (W.id (cs "_find_and_load")) (some W.nothing) } := fun q => absurd (refuseL q { none := true } (u (cs "a")) s0) (by decide +kernel)
theorem load_wrong3 : ¬Law { fns with load := fun W a => loadWith_ W (W.id (cs "_find_and_load")) a none } := fun q => absurd (refuseL q {} (u (cs "a")) s0) (by decide +kernel)

/-! ### PyImport_ImportModuleLevelObject(): the whole module for `import a.b`; None in sys.modules is the answer; a negative level is 0; the module is not looked up a second time; the frames of importlib stay; None as fromlist is asked; another text of the KeyError; lazy submodules are not put in their places; they are looked for without the flag; _handle_fromlist() without `__path__`; the package for a level above 0; an exception of bool(fromlist) is false -/
theorem level_wrong1 : ¬Law { fns with level := fun W => level_ { W with looks := W.looks, text := fun o => (W.text o).map fun t => t.filter (· ≠ 46) } } := fun q => absurd (refuse q {} (some ab) none none 0 s0) (by decide +kernel)
theorem level_wrong2 : ¬Law { fns with level := fun W n g l f v s => match n with
    | some o => (match W.call (.absName o g v) s with | (some a, t) => if (W.call (.lookup a) t).1 = some W.nothing then W.call (.lookup a) t else level_ W n g l f v s | _ => level_ W n g l f v s)
    | none => level_ W n g l f v s } := fun q => absurd (refuse q { found := 2 } (some (u (cs "a"))) none none 0 s0) (by decide +kernel)
theorem level_wrong3 : ¬Law { fns with level := fun W n g l f v => level_ W n g l f (max v 0) } := fun q => absurd (refuse q {} (some ab) none none (-1) s0) (by decide +kernel)
theorem level_wrong4 : ¬Law { fns with level := fun W n g l f v s => match n with
    | some o => (match W.call (.absName o g v) s with
      | (some a, t) => (match W.call (.lookup a) t with | (some m, t) => if m = W.nothing ∨ v ≠ 0 ∨ f ≠ none then level_ W n g l f v s else (some m, (W.num (.ensure m a) t).2) | _ => level_ W n g l f v s)
      | _ => level_ W n g l f v s)
    | none => level_ W n g l f v s } := fun q => absurd (refuse q { found := 3 } (some (u (cs "a"))) none none 0 s0) (by decide +kernel)
theorem level_wrong5 : ¬Law { fns with level := fun W => level_ { W with eff := fun k => match k with | .trim => id | k => W.eff k } } := fun q => absurd (refuse q { bad := 22 } (some ab) none none 0 s0) (by decide +kernel)
theorem level_wrong6 : ¬Law { fns with level := fun W n g l f => level_ (if f = some W.nothing then { W with nothing := W.importlib } else W) n g l f } := fun q => absurd (refuse q {} (some ab) none (some [0]) 0 s0) (by decide +kernel)
theorem level_wrong7 : ¬Law { fns with level := fun W => level_ { W with eff := fun k => match k with | .format c _ o => W.eff (.format c (cs "%R not in sys.modules") o) | k => W.eff k } } := fun q => absurd (refuse q { found := 0 } (some ab) none none 1 s0) (by decide +kernel)
theorem level_wrong8 : ¬Law { fns with level := fun W n g l f v s => let r := level_ W n g l f v { s with hasLazy := 0 }; (r.1, { r.2 with hasLazy := s.hasLazy }) } := fun q => absurd (refuse q {} (some (u (cs "a"))) none none 0 (s0 0 1)) (by decide +kernel)
theorem level_wrong9 : ¬Law { fns with level := fun W => level_ { W with num := fun k => match k with | .clearLazy n _ => W.num (.clearLazy n 0) | k => W.num k } } := fun q => absurd (refuse q {} (some (u (cs "a"))) none none 0 (s0 0 1)) (by decide +kernel)
theorem level_wrong10 : ¬Law { fns with level := fun W => level_ { W with num := fun k s => match k with | .hasAttr _ _ => (1, (W.num k s).2) | k => W.num k s } } := fun q => absurd (refuse q { hasPath := 0 } (some ab) none (some [9]) 0 s0) (by decide +kernel)
theorem level_wrong11 : ¬Law { fns with level := fun W => level_ { W with call := fun k => match k with | .substring o a _ => W.call (.substring o a (Int.ofNat ((dot_ ((W.text o).getD [])).getD 0))) | k => W.call k } } := fun q => absurd (refuse q {} (some ab) none none 1 s0) (by decide +kernel)
theorem level_wrong12 : ¬Law { fns with level := fun W => level_ { W with num := fun k s => match k with | .isTrue _ => (max 0 (W.num k s).1, (W.num k s).2) | k => W.num k s } } := fun q => absurd (refuse q { bad := 32 } (some ab) none (some [9]) 0 s0) (by decide +kernel)
end PyLean.CoreLibs.Iml.Wrong
