import PyLean.CoreLibs.Ime.Proofs

/-! Functions that the laws of Ime refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Ime.Wrong
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Imf (Status)

deriving instance DecidableEq for St
deriving instance DecidableEq for Res
abbrev O0 := List Int
abbrev S0 := List O0
def tx (t : T) : O0 := (t.length : Int) :: t.map fun c => Int.ofNat c.toNat
def bx (b : Bytes) : O0 := (b.length : Int) :: b.map Int.ofNat
def code : Call O0 Nat → O0
  | .str b => 10 :: bx b | .intern b => 11 :: bx b | .decodeFs b => 12 :: bx b | .newList => [13] | .addModule n => 14 :: n | .lookup n => 15 :: n
  | .getAttr o b => 16 :: o ++ bx b | .methodOne o t a => 17 :: o ++ tx t ++ a | .methodObjs o t l => 18 :: o ++ tx t ++ (l.length : Int) :: l.flatten
  | .methodFormat o b f l => 19 :: o ++ bx b ++ bx f ++ (l.length : Int) :: l.flatten | .eval c g l => 20 :: c ++ [-7] ++ g ++ [-7] ++ l | .unmarshal i => [21, i.rest]
def codeN : Num O0 → O0
  | .contains d k => 30 :: d ++ tx k | .setItem d k v => 31 :: d ++ tx k ++ v.getD [-1] | .setItemString d k v => 32 :: d ++ bx k ++ v
def codeE : Eff O0 → O0
  | .remove n => 40 :: n | .format _ t o => 41 :: tx t ++ o | .frozenError st n => 42 :: (if st = .excluded then 1 else 2) :: n
/-- The state is what was called; the calls with the number `bad` fail with the exception [99, bad]. 56: the modules have not the name after the code has run, and no exception is set. 30: the look into the dict is a failure, 57: the dict has the builtins. -/
def W0 (bad : Int) (status : Status := .okay) (info : Info Nat := ⟨false, some [5], 3⟩) (interp : Bool := true) : World O0 Nat S0 where
  nothing := [0]
  importlib := [1]
  interp := interp
  call c s := let n := (code c).head?
    if n = some bad then (none, { s with exc := some [99, bad] }) else
    if bad = 56 ∧ n = some 15 then (none, { s with out := s.out ++ [code c] }) else (some (code c), { s with out := s.out ++ [code c] })
  num c s := let n := (codeN c).head?
    if n = some bad then (-1, { s with exc := some [99, bad] }) else ((if n = some 30 ∧ bad = 57 then 1 else 0), { s with out := s.out ++ [codeN c] })
  eff c s := { s with out := s.out ++ [codeE c] }
  find n s := (status, info, { s with out := s.out ++ [50 :: n] })
  dict m := 60 :: m
  builtins _ := some [6]
  filename c _ := 61 :: c
def s0 : St O0 S0 := ⟨none, []⟩
def G := W0 0
def nm : Bytes := [109]
def no : O0 := [9]
def co : O0 := [8]
/-- Ordinary calls: the code of a module m is run with a file and a cached file; the same for a frozen package. The dict of the module is the globals and the locals, and the module that is found under the name is the answer. -/
theorem exec_use : ∃ out, execPaths_ G nm co (some [1]) (some [2]) s0 = .val (some (15 :: 10 :: bx nm)) ⟨none, out⟩ ∧
    out = [10 :: bx nm, 12 :: bx [2], 12 :: bx [1], 14 :: 10 :: bx nm, 30 :: 60 :: 14 :: 10 :: bx nm ++ tx (cs "__builtins__"), 31 :: 60 :: 14 :: 10 :: bx nm ++ tx (cs "__builtins__") ++ [6], 16 :: 1 :: bx (b8 "_bootstrap_external"),
      18 :: 16 :: 1 :: bx (b8 "_bootstrap_external") ++ tx (cs "_fix_up_module") ++ 4 :: (60 :: 14 :: 10 :: bx nm) ++ (10 :: bx nm) ++ (12 :: bx [1]) ++ (12 :: bx [2]), 20 :: co ++ [-7] ++ (60 :: 14 :: 10 :: bx nm) ++ [-7] ++ (60 :: 14 :: 10 :: bx nm), 15 :: 10 :: bx nm] := ⟨_, by decide +kernel, rfl⟩
theorem frozen_use : (frozen_ (W0 0 .okay ⟨true, some [5], 3⟩) no s0).1 = 1 ∧ (frozen_ (W0 0 .notFound) no s0) = (0, ⟨none, [50 :: no]⟩) := by decide +kernel

/-! ### The magic number and the tag: the two bytes alone, '\n\r', the number of 3.14; no "-", the text of 3.14, with a point -/
theorem magicNumber_wrong1 : ¬Law { fns with magicNumber := 3666 } := fun q => absurd q.magicNumber (by decide +kernel)
theorem magicNumber_wrong2 : ¬Law { fns with magicNumber := Int.ofNat (3666 ||| '\n'.toNat <<< 16 ||| '\r'.toNat <<< 24) } := fun q => absurd q.magicNumber (by decide +kernel)
theorem magicNumber_wrong3 : ¬Law { fns with magicNumber := Int.ofNat (3627 ||| '\r'.toNat <<< 16 ||| '\n'.toNat <<< 24) } := fun q => absurd q.magicNumber (by decide +kernel)
theorem magicTag_wrong1 : ¬Law { fns with magicTag := b8 "cpython315" } := fun q => absurd q.magicTag (by decide +kernel)
theorem magicTag_wrong2 : ¬Law { fns with magicTag := b8 "cpython-314" } := fun q => absurd q.magicTag (by decide +kernel)
theorem magicTag_wrong3 : ¬Law { fns with magicTag := b8 "cpython-3.15" } := fun q => absurd q.magicTag (by decide +kernel)

/-! ### module_dict_for_exec(): the builtins are always set, a failure of the store is not looked at, the module stays after a failure, the module itself is the answer -/
theorem moduleDict_wrong1 : ¬Law { fns with moduleDict := fun W => moduleDict_ { W with num := fun c s => match c with | .contains _ _ => (0, s) | c => W.num c s } } := fun q => absurd (moduleDict_det q (W0 57) no s0) (by decide +kernel)
theorem moduleDict_wrong2 : ¬Law { fns with moduleDict := fun W => moduleDict_ { W with num := fun c s => (max 0 (W.num c s).1, (W.num c s).2) } } := fun q => absurd (moduleDict_det q (W0 31) no s0) (by decide +kernel)
theorem moduleDict_wrong3 : ¬Law { fns with moduleDict := fun W => moduleDict_ { W with eff := fun _ s => s } } := fun q => absurd (moduleDict_det q (W0 30) no s0) (by decide +kernel)
theorem moduleDict_wrong4 : ¬Law { fns with moduleDict := fun W => moduleDict_ { W with dict := id } } := fun q => absurd (moduleDict_det q G no s0) (by decide +kernel)

/-! ### exec_code_in_module(): the module stays after an exception of the code, NULL without an exception, other globals, what the code gives is the answer -/
theorem exec_wrong1 : ¬Law { fns with exec := fun W => exec_ { W with eff := fun c s => match c with | .remove _ => s | c => W.eff c s } } := fun q => absurd (exec_det q (W0 20) no [7] co s0) (by decide +kernel)
theorem exec_wrong2 : ¬Law { fns with exec := fun W => exec_ { W with eff := fun c s => match c with | .format _ _ _ => s | c => W.eff c s } } := fun q => absurd (exec_det q (W0 56) no [7] co s0) (by decide +kernel)
theorem exec_wrong3 : ¬Law { fns with exec := fun W => exec_ { W with call := fun c => match c with | .eval c g _ => W.call (.eval c g W.nothing) | c => W.call c } } := fun q => absurd (exec_det q G no [7] co s0) (by decide +kernel)
theorem exec_wrong4 : ¬Law { fns with exec := fun W n d c s => match W.call (.eval c d d) s with | (none, s) => (none, W.eff (.remove n) s) | (some v, s) => (some v, (W.call (.lookup n) s).2) } := fun q => absurd (exec_det q G no [7] co s0) (by decide +kernel)
theorem exec_wrong5 : ¬Law { fns with exec := fun W => exec_ { W with eff := fun c => match c with | .format c _ o => W.eff (.format c (cs "Loaded module %U not found in sys.modules") o) | c => W.eff c } } := fun q => absurd (exec_det q (W0 56) no [7] co s0) (by decide +kernel)

/-! ### PyImport_ExecCodeModuleObject(): the name in the place of a path that is not given, cpathname is lost, _fix_up_module() comes after the code, a failure of it is not looked at -/
theorem execObject_wrong1 : ¬Law { fns with execObject := fun W n c p => execObject_ { W with filename := fun _ _ => n } n c p } := fun q => absurd (execObject_det q G no co none none s0) (by decide +kernel)
theorem execObject_wrong2 : ¬Law { fns with execObject := fun W n c p _ => execObject_ W n c p none } := fun q => absurd (execObject_det q G no co none (some [3]) s0) (by decide +kernel)
theorem execObject_wrong3 : ¬Law { fns with execObject := fun W n c p cp s => match moduleDict_ W n s with | (none, s) => (none, s) | (some d, s) => exec_ W n d c s } := fun q => absurd (execObject_det q G no co none none s0) (by decide +kernel)
theorem execObject_wrong4 : ¬Law { fns with execObject := fun W n c p cp s => match moduleDict_ W n s with | (none, s) => (none, s) | (some d, s) => match execObject_ W n c p cp s with | (none, s) => exec_ W n d c s | r => r } := fun q => absurd (execObject_det q (W0 18) no co none none s0) (by decide +kernel)
theorem execObject_wrong5 : ¬Law { fns with execObject := fun W n c p cp => execObject_ W n c (p.or cp) cp } := fun q => absurd (execObject_det q G no co none (some [3]) s0) (by decide +kernel)

/-! ### PyImport_ExecCodeModuleWithPathnames(): the two paths the other way round, a cached path alone is the path, None is the path after an exception of _get_sourcefile(), which stays, a path that cannot be decoded is NULL, no fatal error -/
theorem execPaths_wrong1 : ¬Law { fns with execPaths := fun W n c p cp => execPaths_ W n c cp p } := fun q => absurd (execPaths_det q G nm co (some [1]) none s0) (by decide +kernel)
theorem execPaths_wrong2 : ¬Law { fns with execPaths := fun W n c p cp => execPaths_ W n c (p.or cp) cp } := fun q => absurd (execPaths_det q G nm co none (some [2]) s0) (by decide +kernel)
theorem execPaths_wrong3 : ¬Law { fns with execPaths := fun W => execPaths_ { W with call := fun k s => match k with | .methodOne _ _ _ => (some ((W.call k s).1.getD W.nothing), (W.call k s).2) | k => W.call k s } } := fun q => absurd (execPaths_det q (W0 17) nm co none (some [2]) s0) (by decide +kernel)
theorem execPaths_wrong4 : ¬Law { fns with execPaths := fun W n c p cp s => match execPaths_ W n c p cp s with | .val none s => execPaths_ W n c none none s | r => r } := fun q => absurd (execPaths_det q (W0 12) nm co (some [1]) none s0) (by decide +kernel)
theorem execPaths_wrong5 : ¬Law { fns with execPaths := fun W => execPaths_ { W with interp := true } } := fun q => absurd (execPaths_det q (W0 0 .okay ⟨false, none, 0⟩ false) nm co none (some [2]) s0) (by decide +kernel)
/-! ### The two short forms: a path that is not there is '', the cached path gets the path, nothing is run; the path is lost -/
theorem execModule_wrong1 : ¬Law { fns with execModule := fun W n c => execPaths_ W n c (some []) none } := fun q => absurd (execModule_det q G nm co s0) (by decide +kernel)
theorem execModule_wrong2 : ¬Law { fns with execModule := fun W n c => execPaths_ W n c none (some n) } := fun q => absurd (execModule_det q G nm co s0) (by decide +kernel)
theorem execModule_wrong3 : ¬Law { fns with execModule := fun W _ c => execPaths_ W (b8 "__main__") c none none } := fun q => absurd (execModule_det q G nm co s0) (by decide +kernel)
theorem execEx_wrong1 : ¬Law { fns with execEx := fun W n c _ => execPaths_ W n c none none } := fun q => absurd (execEx_det q G nm co (some [1]) s0) (by decide +kernel)
theorem execEx_wrong2 : ¬Law { fns with execEx := fun W n c p => execPaths_ W n c p p } := fun q => absurd (execEx_det q G nm co (some [1]) s0) (by decide +kernel)
theorem execEx_wrong3 : ¬Law { fns with execEx := fun W n c p => execPaths_ W n c none p } := fun q => absurd (execEx_det q G nm co (some [1]) s0) (by decide +kernel)

/-! ### PyImport_ImportFrozenModuleObject(): an unknown name is an error, an excluded one is not found, a package has no `__path__`, the name is the original when there is none, `__origname__` is not set, a failure of its store is not looked at, each module gets a `__path__` -/
theorem frozen_wrong1 : ¬Law { fns with frozen := fun W n s => let r := frozen_ W n s; (if r.1 = 0 then -1 else r.1, r.2) } := fun q => absurd (frozen_det q (W0 0 .notFound) no s0) (by decide +kernel)
theorem frozen_wrong2 : ¬Law { fns with frozen := fun W n s => if (W.find n s).1 = .excluded then (0, (W.find n s).2.2) else frozen_ W n s } := fun q => absurd (frozen_det q (W0 0 .excluded) no s0) (by decide +kernel)
theorem frozen_wrong3 : ¬Law { fns with frozen := fun W => frozen_ { W with find := fun n s => let f := W.find n s; (f.1, { f.2.1 with isPackage := false }, f.2.2) } } := fun q => absurd (frozen_det q (W0 0 .okay ⟨true, none, 3⟩) no s0) (by decide +kernel)
theorem frozen_wrong4 : ¬Law { fns with frozen := fun W n => frozen_ { W with nothing := n } n } := fun q => absurd (frozen_det q (W0 0 .okay ⟨false, none, 3⟩) no s0) (by decide +kernel)
theorem frozen_wrong5 : ¬Law { fns with frozen := fun W => frozen_ { W with num := fun c s => match c with | .setItemString _ k _ => if k = b8 "__origname__" then (0, s) else W.num c s | c => W.num c s } } := fun q => absurd (frozen_det q G no s0) (by decide +kernel)
theorem frozen_wrong6 : ¬Law { fns with frozen := fun W => frozen_ { W with num := fun c s => (0, (W.num c s).2) } } := fun q => absurd (frozen_det q (W0 32) no s0) (by decide +kernel)
theorem frozen_wrong7 : ¬Law { fns with frozen := fun W => frozen_ { W with find := fun n s => let f := W.find n s; (f.1, { f.2.1 with isPackage := true }, f.2.2) } } := fun q => absurd (frozen_det q G no s0) (by decide +kernel)
/-! ### PyImport_ImportFrozenModule(): a name that cannot be made is not found, another name, the str is not interned -/
theorem frozenName_wrong1 : ¬Law { fns with frozenName := fun W n s => if (W.call (.intern n) s).1 = none then (0, (W.call (.intern n) s).2) else frozenName_ W n s } := fun q => absurd (frozenName_det q (W0 11) nm s0) (by decide +kernel)
theorem frozenName_wrong2 : ¬Law { fns with frozenName := fun W _ => frozenName_ W (b8 "__main__") } := fun q => absurd (frozenName_det q G nm s0) (by decide +kernel)
theorem frozenName_wrong3 : ¬Law { fns with frozenName := fun W => frozenName_ { W with call := fun c => match c with | .intern n => W.call (.str n) | c => W.call c } } := fun q => absurd (frozenName_det q G nm s0) (by decide +kernel)

/-! ### The loaders: the other module, another name, NULL without an exception; the module in the place of its method -/
theorem loader_wrong1 : ¬Law { fns with loader := fun W => externalLoader_ W } := fun q => absurd (loader_det q G nm s0) (by decide +kernel)
theorem loader_wrong2 : ¬Law { fns with loader := fun W _ => loader_ W (b8 "BuiltinImporter") } := fun q => absurd (loader_det q G nm s0) (by decide +kernel)
theorem loader_wrong3 : ¬Law { fns with loader := fun W n s => let r := loader_ W n s; if r.1 = none then (none, { r.2 with exc := none }) else r } := fun q => absurd (loader_det q (W0 16) nm s0) (by decide +kernel)
theorem externalLoader_wrong1 : ¬Law { fns with externalLoader := fun W => loader_ W } := fun q => absurd (externalLoader_det q G nm s0) (by decide +kernel)
theorem externalLoader_wrong2 : ¬Law { fns with externalLoader := fun W _ s => W.call (.getAttr W.importlib (b8 "_bootstrap_external")) s } := fun q => absurd (externalLoader_det q G nm s0) (by decide +kernel)
theorem externalLoader_wrong3 : ¬Law { fns with externalLoader := fun W n s => let r := externalLoader_ W n s; (some (r.1.getD W.nothing), r.2) } := fun q => absurd (externalLoader_det q (W0 16) nm s0) (by decide +kernel)
theorem bless_wrong1 : ¬Law { fns with bless := fun W g s => W.call (.methodFormat W.importlib (b8 "_bless_my_loader") (b8 "O") [g]) s } := fun q => absurd (bless_det q G no s0) (by decide +kernel)
theorem bless_wrong2 : ¬Law { fns with bless := fun W g s => let r := bless_ W g s; (some (r.1.getD W.nothing), r.2) } := fun q => absurd (bless_det q (W0 19) no s0) (by decide +kernel)
theorem bless_wrong3 : ¬Law { fns with bless := fun W _ => bless_ W W.nothing } := fun q => absurd (bless_det q G no s0) (by decide +kernel)
theorem moduleRepr_wrong1 : ¬Law { fns with moduleRepr := fun W m s => match W.call (.getAttr W.importlib (b8 "_bootstrap_external")) s with | (none, s) => (none, s) | (some e, s) => W.call (.methodFormat e (b8 "_module_repr") (b8 "O") [m]) s } := fun q => absurd (moduleRepr_det q G no s0) (by decide +kernel)
theorem moduleRepr_wrong2 : ¬Law { fns with moduleRepr := fun W m s => let r := moduleRepr_ W m s; (some (r.1.getD W.nothing), r.2) } := fun q => absurd (moduleRepr_det q (W0 19) no s0) (by decide +kernel)
theorem moduleRepr_wrong3 : ¬Law { fns with moduleRepr := fun W m s => W.call (.methodFormat W.importlib (b8 "_module_repr_from_spec") (b8 "O") [m]) s } := fun q => absurd (moduleRepr_det q G no s0) (by decide +kernel)

/-! ### The file names: 9 is a code object with the constants 8, 5 and 7, 8 one with the constant 7; 20 and 21 are two str with the same text, 22 is another one, 30 the new one. -/
def C0 : Codes Nat where
  consts c := if c = 9 then [8, 5, 7] else if c = 8 then [7] else []
  isCode c := c = 9 ∨ c = 8 ∨ c = 7
  text o := if o = 21 then [20] else [o]
  depth c := if c = 9 then 2 else if c = 8 then 1 else 0
  deeper c k h i := by
    by_cases c9 : c = 9
    · subst c9
      simp only [if_true, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> subst h <;> simp at i ⊢
    · by_cases c8 : c = 8
      · subst c8
        simp at h
        subst h
        simp
      · simp [c9, c8] at h
def names1 : Nat → Nat := fun c => if c = 7 then 21 else 20
def names2 : Nat → Nat := fun c => if c = 8 then 22 else 20
def see (f : Nat → Nat) : List Nat := [f 9, f 8, f 7]
/-- All three are changed; the code object 8 with another name keeps it, and 7, which is also a constant of 9, is changed by that way. -/
theorem update_use : see (updateCompiled_ C0 9 30 names1) = [30, 30, 30] ∧ see (updateCompiled_ C0 9 30 names2) = [30, 22, 30] ∧ see (update_ C0 8 20 30 names2) = [20, 22, 20] := by decide +kernel
/-! only the outer one, the name of a constant is not looked at, the constants of one with another name too, the outer one stays -/
theorem update_wrong1 : ¬Law { fns with update := fun _ co _ new names x => if x = co then new else names x } := fun q => absurd (congrArg see (update_det q C0 9 20 30 names1)) (by decide +kernel)
theorem update_wrong2 : ¬Law { fns with update := fun C co old new => update_ { C with text := fun _ => [] } co old new } := fun q => absurd (congrArg see (update_det q C0 9 20 30 names2)) (by decide +kernel)
theorem update_wrong3 : ¬Law { fns with update := fun C co old new names => (C.consts co).foldl (fun names k => if C.isCode k then update_ C k old new names else names) (update_ C co old new names) } := fun q => absurd (congrArg see (update_det q C0 8 20 30 names2)) (by decide +kernel)
theorem update_wrong4 : ¬Law { fns with update := fun C co old new names x => if x = co then names x else update_ C co old new names x } := fun q => absurd (congrArg see (update_det q C0 9 20 30 names1)) (by decide +kernel)
/-! the same text as another object comes in, the new name is looked for, only the outer one -/
theorem updateCompiled_wrong1 : ¬Law { fns with updateCompiled := fun C co new names => update_ C co (names co) new names } := fun q => absurd (congrArg see (updateCompiled_det q C0 9 21 (fun _ => 20))) (by decide +kernel)
theorem updateCompiled_wrong2 : ¬Law { fns with updateCompiled := fun C co new names => update_ C co new new names } := fun q => absurd (congrArg see (updateCompiled_det q C0 9 30 names1)) (by decide +kernel)
theorem updateCompiled_wrong3 : ¬Law { fns with updateCompiled := fun _ co new names x => if x = co then new else names x } := fun q => absurd (congrArg see (updateCompiled_det q C0 9 30 names1)) (by decide +kernel)
end PyLean.CoreLibs.Ime.Wrong
