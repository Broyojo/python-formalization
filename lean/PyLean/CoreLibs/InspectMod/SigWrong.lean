import PyLean.CoreLibs.InspectMod.BindRows

/-! Wrong functions for `Signature` and `BoundArguments`, and the laws of binding as statements about a function. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

section
variable {U : Type}
abbrev P0 := Param Nat
/-- The parameter `n` of the kind `k`. -/
def pr (n : String) (k : Kind := .posKw) (d : Option Nat := none) (a : Option Nat := none) (id : Nat := 0) : P0 := { id := id, name := cs n, kind := k, dflt := d, ann := a }

/-! ### `Signature` -/

/-- Wrong: the parameters are taken in reverse; a name twice passes; the exception of the iterable comes first; a parameter without default after one with it passes; the parameters are not checked for None either; the return
annotation is lost. -/
theorem sInitWrong :
    ¬ Only (SInitIs (U := Nat)) (fun i => match i.1 with | some l => sInit (some { l with items := l.items.reverse }, i.2) | none => sInit i) ∧
    ¬ Only (SInitIs (U := Nat)) (fun i => sInit (i.1, i.2.1, false)) ∧
    ¬ Only (SInitIs (U := Nat)) (fun i => match i.1.bind (·.stop) with | some e => raise e | none => sInit i) ∧
    ¬ Only (SInitIs (U := Nat)) (fun i => match i.1 with
      | some l => fun s => (match sInit (some { l with items := l.items.map fun p => { p with dflt := none } }, i.2) s with
        | (.ok _, x) => (.ok (), { x with params := some l.items })
        | (.error e, x) => (.error e, x))
      | none => sInit i) ∧
    ¬ Only (SInitIs (U := Nat)) (fun i => sInit (i.1, none, i.2.2)) :=
  ⟨notOnly sInitE (some ⟨[pr "a" .kwOnly, pr "b" .posOnly], none⟩, none, true) {} (by decide +kernel), notOnly sInitE (some ⟨[pr "a", pr "a"], none⟩, none, true) {} (by decide +kernel),
    notOnly sInitE (some ⟨[pr "a", pr "a"], some (.user 1)⟩, none, true) {} (by decide +kernel), notOnly sInitE (some ⟨[pr "a" .posKw (some 1), pr "b"], none⟩, none, true) {} (by decide +kernel),
    notOnly sInitE (none, some 1, true) {} (by decide +kernel)⟩
def s1 : SigS Nat := ⟨some [pr "a", pr "b" .kwOnly], some (some 6)⟩
/-- Wrong: an unset slot is empty. `__reduce__` without the annotation; a list where an AttributeError belongs; the parameters reversed. `__setstate__`: a missing key is `_empty`; nothing is stored; the parameters
are lost. -/
theorem sSlotsWrong :
    ¬ Only (fun s => SlotIsC (σ := Unit) (β := List P0) (U := Nat) "Signature" "_parameters" (SigS.params s)) (fun s => pure (s.params.getD [])) ∧
    ¬ Only (fun s => SlotIsC (σ := Unit) (β := Option Nat) (U := Nat) "Signature" "_return_annotation" (SigS.ret s)) (fun s => pure (s.ret.getD none)) ∧
    ¬ Only (SReduceIs (σ := Unit) (U := Nat)) (fun s => do let r ← sReduce s; pure (r.1, [])) ∧ ¬ Only (SReduceIs (σ := Unit) (U := Nat)) (fun s => pure (s.params.getD [], [(cs "_return_annotation", s.ret.getD none)])) ∧
    ¬ Only (SReduceIs (σ := Unit) (U := Nat)) (fun s => do let r ← sReduce s; pure (r.1.reverse, r.2)) ∧
    ¬ Only (SSetIs (U := Nat)) (fun d => setRet ((d.lookup (cs "_return_annotation")).getD none)) ∧ ¬ Only (SSetIs (U := Nat)) (fun d => do let _ ← item "_return_annotation" d) ∧
    ¬ Only (SSetIs (U := Nat)) (fun d => do sSetstate d; fun s => (.ok (), { s with params := none })) :=
  ⟨notOnly sParamsE {} () (by decide +kernel), notOnly sRetE {} () (by decide +kernel), notOnly sReduceE s1 () (by decide +kernel), notOnly sReduceE {} () (by decide +kernel), notOnly sReduceE s1 () (by decide +kernel),
    notOnly sSetE [] {} (by decide +kernel), notOnly sSetE [(cs "_return_annotation", none)] {} (by decide +kernel), notOnly sSetE [(cs "_return_annotation", none)] s1 (by decide +kernel)⟩
/-- Wrong: None as `parameters` keeps those of the object; the new parameters are not checked; the annotation of the object is lost. -/
theorem sReplaceWrong : ¬ Only (SReplaceIs (σ := Unit) (U := Nat)) (fun i => sReplace (i.1, (match i.2.1 with | some none => none | p => p), i.2.2)) ∧
    ¬ Only (SReplaceIs (σ := Unit) (U := Nat)) (fun i => match i.2.1 with | some (some l) => pure ⟨some l.items, some (i.2.2.getD (i.1.ret.getD none))⟩ | _ => sReplace i) ∧
    ¬ Only (SReplaceIs (σ := Unit) (U := Nat)) (fun i => sReplace (i.1, i.2.1, some (i.2.2.getD none))) :=
  ⟨notOnly sReplaceE (s1, some none, none) () (by decide +kernel), notOnly sReplaceE (s1, some (some ⟨[pr "a", pr "a"], none⟩), none) () (by decide +kernel), notOnly sReplaceE (s1, none, none) () (by decide +kernel)⟩
def g1 : Sig Nat := ⟨[pr "a" .posKw none none 1, pr "b" .kwOnly none none 2, pr "c" .kwOnly (some 1) none 3], some 6⟩
def g2 : Sig Nat := ⟨[pr "a" .posKw none none 4, pr "c" .kwOnly (some 1) none 5, pr "b" .kwOnly none none 6], some 6⟩
/-- Wrong: the order of the keyword-only parameters counts; the return annotation does not; False for what is no Signature; the names of positional parameters do not count. -/
theorem sEqWrong : ¬ Only (SEqIs T) (fun i => match i.2 with | .of t => do pure (.bool (← tupEq T i.1.params t.params)) | _ => sEq T i) ∧
    ¬ Only (SEqIs T) (fun i => match i.2 with | .of t => sEq T (i.1, .of { t with ret := i.1.ret }) | _ => sEq T i) ∧ ¬ Only (SEqIs T) (fun i => match i.2 with | .foreign => pure (.bool false) | _ => sEq T i) ∧
    ¬ Only (SEqIs T) (fun i => match i.2 with | .of t => sEq T ({ i.1 with params := kwOnly i.1.params }, .of { t with params := kwOnly t.params }) | _ => sEq T i) :=
  ⟨notOnly (sEqE T) (g1, .of g2) {} (by decide +kernel), notOnly (sEqE T) (g1, .of { g2 with ret := some 5 }) {} (by decide +kernel), notOnly (sEqE T) (g1, .foreign) {} (by decide +kernel),
    notOnly (sEqE T) (g1, .of { g2 with params := pr "z" :: g2.params.tail }) {} (by decide +kernel)⟩
/-- Wrong: the order of the keyword-only parameters counts; the return annotation is left out; what cannot be hashed is passed over. -/
theorem sHashWrong : ¬ Only (SHashIs T) (fun s => do let l ← hashAll T s.params; let r ← hashO T s.ret; pure (T.tupHash [T.tupHash l, T.setHash [], r])) ∧
    ¬ Only (SHashIs T) (fun s => sHash T { s with ret := none }) ∧ ¬ Only (SHashIs T) (fun s => tryX (sHash T s) fun _ => some (pure 0)) :=
  ⟨notOnly (sHashE T) g1 {} (by decide +kernel), notOnly (sHashE T) g1 {} (by decide +kernel), notOnly (sHashE T) g1 { fail := [7] } (by decide +kernel)⟩
def g3 : Sig Nat := ⟨[pr "a" .posOnly, pr "b" .kwOnly (some 1)], some 6⟩
/-- Wrong: no `/`; no `*`; the width is not used; a list as long as the width is broken; no return annotation; the flag of quotes is not passed on. -/
theorem sFormatWrong : ¬ Only (SFormatIs T) (fun i => sFormat T ({ i.1 with params := i.1.params.map fun p => if p.kind = .posOnly then { p with kind := .posKw } else p }, i.2)) ∧
    ¬ Only (SFormatIs T) (fun i => do let t ← sFormat T i; pure (t.filter (· ≠ 42))) ∧ ¬ Only (SFormatIs T) (fun i => sFormat T (i.1, none, i.2.2)) ∧
    ¬ Only (SFormatIs T) (fun i => sFormat T (i.1, i.2.1.map (· - 1), i.2.2)) ∧ ¬ Only (SFormatIs T) (fun i => sFormat T ({ i.1 with ret := none }, i.2)) ∧ ¬ Only (SFormatIs T) (fun i => sFormat T (i.1, i.2.1, true)) :=
  ⟨notOnly (sFormatE T) (g3, none, true) {} (by decide +kernel), notOnly (sFormatE T) (g3, none, true) {} (by decide +kernel), notOnly (sFormatE T) (g3, some 3, true) {} (by decide +kernel),
    notOnly (sFormatE T) (⟨[pr "a"], none⟩, some 3, true) {} (by decide +kernel), notOnly (sFormatE T) (g3, none, true) {} (by decide +kernel), notOnly (sFormatE T) (g3, none, false) {} (by decide +kernel)⟩
/-- Wrong `__str__`: annotations without quotes; no parentheses; broken into lines. Wrong `__repr__`: the class is always Signature; in quotation marks; the bare text. -/
theorem sStrWrong : ¬ Only (fun s => SFormatIs T (s, none, true)) (fun s => sFormat T (s, none, false)) ∧ ¬ Only (fun s => SFormatIs T (s, none, true)) (fun s => do let t ← sStr T s; pure (t.filter (· ≠ 40))) ∧
    ¬ Only (fun s => SFormatIs T (s, none, true)) (fun s => sFormat T (s, some 0, true)) ∧
    ¬ Only (SReprIs T) (fun i => sRepr T (i.1, cs "Signature")) ∧ ¬ Only (SReprIs T) (fun i => do let t ← sStr T i.1; pure (cs "<" ++ i.2 ++ cs " \"" ++ t ++ cs "\">")) ∧ ¬ Only (SReprIs T) (fun i => sStr T i.1) :=
  ⟨notOnly (sStrE T) g3 {} (by decide +kernel), notOnly (sStrE T) g3 {} (by decide +kernel), notOnly (sStrE T) g3 {} (by decide +kernel), notOnly (sReprE T) (g3, cs "S") {} (by decide +kernel),
    notOnly (sReprE T) (g3, cs "S") {} (by decide +kernel), notOnly (sReprE T) (g3, cs "S") {} (by decide +kernel)⟩

/-! ### Binding -/

abbrev BindFn (U : Type) := Bool → List (Param U) → List U → List (PStr × U) → Except PStr (Args U)
/-- `f` has the outcome of `bindSpec`, value or text, for every signature and call. -/
def IsBind (f : BindFn U) : Prop := ∀ part ps args kw, (ps.map (·.name)).Nodup → f part ps args kw = bindSpec part ps args kw
/-- The same for `bind` and `bind_partial`, which have no flag. -/
def IsBind1 (part : Bool) (f : List (Param U) → List U → List (PStr × U) → Except PStr (Args U)) : Prop := ∀ ps args kw, (ps.map (·.name)).Nodup → f ps args kw = bindSpec part ps args kw
theorem isBind : IsBind (bind (U := U)) := fun part ps args kw h => bind_spec part ps args kw h
theorem isBind1 (part : Bool) : IsBind1 (U := U) part (bind part) := fun ps args kw h => bind_spec part ps args kw h
theorem notBind {f : BindFn Nat} (part : Bool) (ps : List P0) (args : List Nat) (kw : List (PStr × Nat)) (h : (ps.map (·.name)).Nodup) (hn : f part ps args kw ≠ bind part ps args kw) : ¬ IsBind f :=
  fun h' => hn ((h' part ps args kw h).trans (isBind part ps args kw h).symm)
theorem notBind1 {part : Bool} {f : List P0 → List Nat → List (PStr × Nat) → Except PStr (Args Nat)} (ps : List P0) (args : List Nat) (kw : List (PStr × Nat)) (h : (ps.map (·.name)).Nodup)
    (hn : f ps args kw ≠ bind part ps args kw) : ¬ IsBind1 part f := fun h' => hn ((h' ps args kw h).trans (isBind1 part ps args kw h).symm)
/-- Wrong: the keyword wins over the positional argument; keywords that reach nothing are dropped; the defaults are among the arguments; a missing argument is passed over; an empty `*args` is among the arguments; the
flag is not used. -/
theorem bindWrong :
    ¬ IsBind (U := Nat) (fun part ps args kw => match bind part ps args kw with | .error _ => bind part ps [] kw | r => r) ∧
    ¬ IsBind (U := Nat) (fun part ps args kw => bind part ps args (kw.filter fun x => x.1 ∈ ps.map (·.name))) ∧
    ¬ IsBind (U := Nat) (fun part ps args kw => (bind part ps args kw).map fun ar => withDefaults ar ps) ∧
    ¬ IsBind (U := Nat) (fun _ ps args kw => bind true ps args kw) ∧
    ¬ IsBind (U := Nat) (fun part ps args kw => (bind part ps args kw).map fun ar => ar ++ (ps.filter fun p => p.kind = .varPos ∧ has p.name ar = false).map fun p => (p.name, .tup [])) ∧
    ¬ IsBind (U := Nat) (fun _ ps args kw => bind false ps args kw) :=
  ⟨notBind false [pr "a"] [1] [(cs "a", 2)] (by decide) (by decide +kernel), notBind false [pr "a"] [1] [(cs "b", 2)] (by decide) (by decide +kernel), notBind false [pr "a" .posKw (some 5)] [] [] (by decide) (by decide +kernel),
    notBind false [pr "a"] [] [] (by decide) (by decide +kernel), notBind false [pr "a" .varPos] [] [] (by decide) (by decide +kernel), notBind true [pr "a"] [] [] (by decide) (by decide +kernel)⟩
/-- Wrong for `bind`: that of `bind_partial`; without keywords; without a look at too many arguments. Wrong for `bind_partial`: that of `bind`; without keywords; everything passes. -/
theorem bind1Wrong : ¬ IsBind1 (U := Nat) false (bind true) ∧ ¬ IsBind1 (U := Nat) false (fun ps args _ => bind false ps args []) ∧ ¬ IsBind1 (U := Nat) false (fun ps args kw => bind false ps (args.take ps.length) kw) ∧
    ¬ IsBind1 (U := Nat) true (bind false) ∧ ¬ IsBind1 (U := Nat) true (fun ps args _ => bind true ps args []) ∧ ¬ IsBind1 (U := Nat) true (fun ps args kw => .ok (((bind true ps args kw).toOption).getD [])) :=
  ⟨notBind1 [pr "a"] [] [] (by decide) (by decide +kernel), notBind1 [pr "a"] [] [(cs "a", 1)] (by decide) (by decide +kernel), notBind1 [pr "a"] [1, 2] [] (by decide) (by decide +kernel),
    notBind1 [pr "a"] [] [] (by decide) (by decide +kernel), notBind1 [pr "a"] [] [(cs "a", 1)] (by decide) (by decide +kernel), notBind1 [pr "a"] [1, 2] [] (by decide) (by decide +kernel)⟩

/-! ### `BoundArguments` -/

def ab : List P0 := [pr "a" .posKw (some 1), pr "b" .posKw (some 2), pr "c" .varPos, pr "d" .kwOnly, pr "e" .varKw]
/-- Wrong `args`: every positional value, also after a gap; the tuple of `*args` as one item is not possible, so without it; the keyword-only ones too. Wrong `kwargs`: what is in `args` too; the dict of `**kwargs`
left out; what comes after a gap left out. -/
theorem argsWrong : ¬ OnlyP (ArgsIs (U := Nat)) (fun i => (i.2.filter fun p => decide (plain p)).flatMap fun p => spread (i.1.lookup p.name)) ∧
    ¬ OnlyP (ArgsIs (U := Nat)) (fun i => argsOf i.1 (i.2.filter fun p => p.kind ≠ .varPos)) ∧ ¬ OnlyP (ArgsIs (U := Nat)) (fun i => i.2.flatMap fun p => spread (i.1.lookup p.name)) ∧
    ¬ OnlyP (KwargsIs (U := Nat)) (fun i => kwargsAll i.1 i.2 true []) ∧ ¬ OnlyP (KwargsIs (U := Nat)) (fun i => kwargsAll i.1 (i.2.filter fun p => p.kind ≠ .varKw) false []) ∧
    ¬ OnlyP (KwargsIs (U := Nat)) (fun i => kwargsAll i.1 (i.2.filter fun p => ¬ plain p) false []) :=
  ⟨notOnlyP argsE ([(cs "b", .one 5)], ab) (by decide +kernel), notOnlyP argsE ([(cs "a", .one 5), (cs "b", .one 5), (cs "c", .tup [6])], ab) (by decide +kernel), notOnlyP argsE ([(cs "d", .one 5)], ab) (by decide +kernel),
    notOnlyP kwargsE ([(cs "a", .one 5)], ab) (by decide +kernel), notOnlyP kwargsE ([(cs "e", .dict [(cs "x", 5)])], ab) (by decide +kernel), notOnlyP kwargsE ([(cs "b", .one 5)], ab) (by decide +kernel)⟩
def IsDefaults (f : Args U → List (Param U) → Args U) : Prop := ∀ ar ps r, (ps.map (·.name)).Nodup → (DefaultsIs ar ps r ↔ r = f ar ps)
theorem isDefaults : IsDefaults (withDefaults (U := U)) := fun ar ps r h => defaults_iff ar ps h r
theorem notDefaults {f : Args Nat → List P0 → Args Nat} (ar : Args Nat) (ps : List P0) (h : (ps.map (·.name)).Nodup) (hn : f ar ps ≠ withDefaults ar ps) : ¬ IsDefaults f :=
  fun h' => hn ((isDefaults ar ps _ h).1 ((h' ar ps _ h).2 rfl))
/-- Wrong: the new values at the end; no empty tuple and dict; what has a value gets its default too; a parameter without a value gets an empty tuple. -/
theorem defaultsWrong : ¬ IsDefaults (U := Nat) (fun ar ps => ar ++ (withDefaults ar ps).filter fun x => has x.1 ar = false) ∧ ¬ IsDefaults (U := Nat) (fun ar ps => withDefaults ar (ps.filter fun p => !isVar p)) ∧
    ¬ IsDefaults (U := Nat) (fun _ ps => withDefaults [] ps) ∧ ¬ IsDefaults (U := Nat) (fun ar ps => ps.map fun p => (p.name, (after ar p).getD (.tup []))) :=
  ⟨notDefaults [(cs "b", .one 5)] ab (by decide) (by decide +kernel), notDefaults [] ab (by decide) (by decide +kernel), notDefaults [(cs "a", .one 5)] ab (by decide) (by decide +kernel), notDefaults [] ab (by decide) (by decide +kernel)⟩
def b1 : BA Nat Nat := ⟨some [(cs "a", .one 1)], some 5⟩
/-- Wrong: `__init__` without the arguments; `signature` as a value where it is not set; `__getstate__` without a look at the slots; `__setstate__` all or nothing. -/
theorem bSlotsWrong : ¬ Only (BInitIs (U := Nat) (G := Nat)) (fun i _ => (.ok (), ⟨some [], some i.1⟩)) ∧
    ¬ Only (fun b : BA Nat Nat => SlotIsC (σ := Unit) (β := Nat) (U := Nat) "BoundArguments" "_signature" (BA.sig b)) (fun b : BA Nat Nat => pure (b.sig.getD 0)) ∧
    ¬ Only (BGetIs (U := Nat) (G := Nat) (σ := Unit)) (fun b => pure (b.sig.getD 0, b.args.getD [])) ∧ ¬ Only (BGetIs (U := Nat) (G := Nat) (σ := Unit)) (fun b => do let r ← bGetstate b; pure (r.1, [])) ∧
    ¬ Only (BGetIs (U := Nat) (G := Nat) (σ := Unit)) (fun b => do let _ ← slotC "BoundArguments" "arguments" b.args; bGetstate b) ∧
    ¬ Only (BSetIs (U := Nat) (G := Nat)) (fun d s => match d with | (some _, some _) => bSetstate d s | _ => (.error (.py "KeyError" (repr (cs "arguments"))), s)) ∧
    ¬ Only (BSetIs (U := Nat) (G := Nat)) (fun d => bSetstate (d.1, some (d.2.getD []))) ∧ ¬ Only (BSetIs (U := Nat) (G := Nat)) (fun d s => match bSetstate d s with | (r, x) => (r, { x with args := s.args })) :=
  ⟨notOnly bInitE (5, [(cs "a", .one 1)]) {} (by decide +kernel), notOnly bSigE {} () (by decide +kernel), notOnly bGetE {} () (by decide +kernel), notOnly bGetE b1 () (by decide +kernel), notOnly bGetE {} () (by decide +kernel),
    notOnly bSetE (some 5, none) {} (by decide +kernel), notOnly bSetE (some 5, none) {} (by decide +kernel), notOnly bSetE (some 5, some []) {} (by decide +kernel)⟩
/-- Wrong: only the arguments count; the arguments are compared although the signatures differ; the order of the arguments counts; False for another class. -/
theorem bEqWrong : ¬ Only (BEqIs T) (fun i => match i.2 with | .of t => bEq T (i.1, .of (i.1.1, t.2)) | _ => bEq T i) ∧
    ¬ Only (BEqIs T) (fun i => match i.2 with | .of t => do let _ ← argsEq T t.2 i.1.2; bEq T i | _ => bEq T i) ∧
    ¬ Only (BEqIs T) (fun i => match i.2 with | .of t => if i.1.2.map (·.1) = t.2.map (·.1) then bEq T i else pure (.bool false) | _ => bEq T i) ∧
    ¬ Only (BEqIs T) (fun i => match i.2 with | .foreign => pure (.bool false) | _ => bEq T i) :=
  ⟨notOnly (bEqE T) ((g1, []), .of (g3, [])) {} (by decide +kernel), notOnly (bEqE T) ((g1, [(cs "a", .one 1)]), .of (g3, [(cs "a", .one 1)])) {} (by decide +kernel),
    notOnly (bEqE T) ((g1, [(cs "a", .one 1), (cs "b", .one 2)]), .of (g1, [(cs "b", .one 2), (cs "a", .one 1)])) {} (by decide +kernel), notOnly (bEqE T) ((g1, []), .foreign) {} (by decide +kernel)⟩
/-- Wrong: without the names; the class is always BoundArguments; an exception of a repr is passed over. -/
theorem bReprWrong : ¬ Only (BReprIs T) (fun i => bRepr T (i.1.map fun x => ([], x.2), i.2)) ∧ ¬ Only (BReprIs T) (fun i => bRepr T (i.1, cs "BoundArguments")) ∧
    ¬ Only (BReprIs T) (fun i => tryX (bRepr T i) fun _ => some (pure [])) :=
  ⟨notOnly (bReprE T) ([(cs "a", .one 1)], cs "B") {} (by decide +kernel), notOnly (bReprE T) ([(cs "a", .one 1)], cs "B") {} (by decide +kernel), notOnly (bReprE T) ([(cs "a", .one 1)], cs "B") { fail := [3] } (by decide +kernel)⟩

/-! ### The laws -/

/-- `bind` takes the calls that the function itself takes, and gives the same values. -/
def BindTakesCalls : Prop := ∀ (U : Type) (ps : List (Param U)) (args : List U) (kw : List (PStr × U)), Valid ps → (kw.map (·.1)).Nodup → (bind false ps args kw).toOption = (call false ps args kw).map given
/-- False: `def f(a=1, b=2, /)` and `f(b=3)`. -/
theorem bindTakesCalls_refuted : ¬ BindTakesCalls := fun h =>
  absurd (h Nat [pr "a" .posOnly (some 1), pr "b" .posOnly (some 2)] [] [(cs "b", 3)] ⟨by simp [pr, Kind.num], by decide, by simp [pr]⟩ (by decide)) (by decide +kernel)
/-- `bind_partial` takes a call that later arguments can complete. -/
def BindPartialTakes : Prop := ∀ (U : Type) (ps : List (Param U)) (a a' : List U) (kw : List (PStr × U)), Valid ps → (kw.map (·.1)).Nodup → (call false ps (a ++ a') kw).isSome → (bind true ps a kw).toOption.isSome
/-- False: `def f(a, /, **kw)`, `f(5, a=1)`, and `bind_partial(a=1)`. -/
theorem bindPartialTakes_refuted : ¬ BindPartialTakes := fun h =>
  absurd (h Nat [pr "a" .posOnly, pr "k" .varKw] [] [5] [(cs "a", 1)] ⟨by simp [pr, Kind.num], by decide, by simp [pr]⟩ (by decide) (by decide +kernel)) (by decide +kernel)
/-- With no keyword for an omitted positional-only parameter behind another omitted one (`PosOk`), both are true, for `bind` and, with parameters left open, for `bind_partial`; and what is bound makes the same
call again, before and after `apply_defaults`. -/
def BindLaw : Prop := ∀ (U : Type) (ps : List (Param U)) (args : List U) (kw : List (PStr × U)), Valid ps → (kw.map (·.1)).Nodup →
  (∀ part, PosOk part kw ps args → (bind part ps args kw).toOption = (call part ps args kw).map given) ∧
  ∀ es, call false ps args kw = some es → call false ps (argsOf (given es) ps) (kwargsOf (given es) ps false []) = some es ∧ withDefaults (given es) ps = values es ∧
    (call false ps (argsOf (values es) ps) (kwargsOf (values es) ps false [])).map values = some (values es) ∧
    kwargsAll (given es) ps false [] = ones (kwargsOf (given es) ps false []) ∧ kwargsAll (values es) ps false [] = ones (kwargsOf (values es) ps false [])
theorem bindLaw_proven : BindLaw := fun _ ps args kw hv hk => ⟨fun part h => bind_call part ps args kw hv h, fun _ h => ⟨args_kwargs_call hv hk h, apply_defaults_values hv hk h, apply_defaults_call hv hk h, kwargs_given hv hk h⟩⟩
/-- The keywords of a `BoundArguments` name no parameter `*args`, as no keyword can give it a value. -/
def KwargsNoTuple : Prop := ∀ (U : Type) (ps : List (Param U)) (args : List U) (kw : List (PStr × U)) (ar : Args U), Valid ps → bind true ps args kw = .ok ar →
  ∀ p ∈ ps, p.kind = .varPos → has p.name (kwargsAll (withDefaults ar ps) ps false []) = false
/-- False: `def f(a, *b)`, `bind_partial()` and `apply_defaults()`: the keywords are `{'b': ()}`. -/
theorem kwargsNoTuple_refuted : ¬ KwargsNoTuple := fun h =>
  absurd (h Nat [pr "a", pr "b" .varPos] [] [] [] ⟨by simp [pr, Kind.num], by decide, by simp [pr]⟩ (by decide +kernel) (pr "b" .varPos) (by simp) rfl) (by decide +kernel)
end
end PyLean.CoreLibs.InspectMod
