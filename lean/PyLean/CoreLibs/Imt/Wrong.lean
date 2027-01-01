import PyLean.CoreLibs.Imt.Proofs

/-! Functions that the laws of Imt refuse, each with one change: one call in a small world has another answer, or leaves another state, than the law does. -/

namespace PyLean.CoreLibs.Imt.Wrong
open PyLean.CoreLibs.Flp (T cs)
set_option synthInstance.maxSize 1000

/-- Places are numbers, 0 is the table of config.c; out tells the calls. An object is the name that it was made from. -/
def W0 (works : Bool := true) (bad : Nat := 99) : World Nat Nat (List (List Nat)) Bytes where
  realloc p n s := (if works then some 5 else none, s ++ [[1, p.getD 77, n]])
  malloc n s := (if works then some 6 else none, s ++ [[2, n]])
  free p s := s ++ [[3, p.getD 77]]
  newList s := (bad != 0, s ++ [[4]])
  str b s := (if s.length = bad then none else some b, s ++ [5 :: b])
  append b s := (s.length != bad, s ++ [6 :: b])
def e (c : Nat) (f : Option Nat := some c) : Entry Nat := ⟨[c], f⟩
def s0 (internal : Option Nat := none) (copy : Option Nat := none) (inittab : Nat := 0) : St Nat Nat (List (List Nat)) := ⟨inittab, copy, internal, fun p => if p = 0 then [e 97, e 98 none] else if p = 5 then [e 97, e 98 none, e 99] else [], []⟩
/-- The state with the places 0, 5 and 6 alone -/
structure V where
  inittab : Nat
  copy : Option Nat
  internal : Option Nat
  mem : List (List (Entry Nat))
  out : List (List Nat)
  deriving DecidableEq
def see (s : St Nat Nat (List (List Nat))) : V := ⟨s.inittab, s.copy, s.internal, [0, 5, 6].map s.mem, s.out⟩
def seen (r : Res Int Nat Nat (List (List Nat))) : Option Int × T × T × V := match r with | .val a s => (some a, ([] : T), ([] : T), see s) | .fatal f t s => (none, f, t, see s)
/-- The first extension copies the table of config.c, a second one goes behind it; then the copy of the runtime is made, and its names are listed. -/
theorem extend_use : seen (extend_ (W0) [e 99] (s0)) = (some 0, [], [], ⟨5, some 5, none, [[e 97, e 98 none], [e 97, e 98 none, e 99], []], [[1, 77, 64]]⟩) ∧
    seen (extend_ (W0) [e 100, e 97] (s0 none (some 5) 5)) = (some 0, [], [], ⟨5, some 5, none, [[e 97, e 98 none], [e 97, e 98 none, e 99, e 100, e 97], []], [[1, 5, 96]]⟩) ∧
    see (init_ (W0) (s0)).2 = ⟨0, none, some 6, [[e 97, e 98 none], [e 97, e 98 none, e 99], [e 97, e 98 none]], [[2, 48]]⟩ ∧ (getNames_ (W0) [e 97, e 98 none] []).1 = some [[97], [98]] := by decide +kernel

/-! ### lookup_inittab_entry(): the last one, never one, those without initfunc do not count -/
theorem lookup_wrong1 : ¬Law { fns with lookup := fun n t => (t.reverse.findIdx? fun e => e.name = n).map fun i => t.length - 1 - i } := fun q => absurd (lookup_det q [97] [e 97, e 97]) (by decide +kernel)
theorem lookup_wrong2 : ¬Law { fns with lookup := fun _ _ => none } := fun q => absurd (lookup_det q [97] [e 97]) (by decide +kernel)
theorem lookup_wrong3 : ¬Law { fns with lookup := fun n t => t.findIdx? fun e => e.name = n ∧ e.init.isSome } := fun q => absurd (lookup_det q [97] [e 97 none]) (by decide +kernel)
/-! ### PyImport_ExtendInittab(): the new entries come first, the old ones are lost, no place for the end, inittab_copy is not kept, no error when there is no memory, no fatal error -/
theorem extend_wrong1 : ¬Law { fns with extend := fun W new s => match extend_ W new s with | .val 0 t => .val 0 { t with mem := fun x => if x = t.inittab ∧ new ≠ [] then new ++ s.mem s.inittab else t.mem x } | r => r } := fun q => absurd (congrArg seen (extend_det q (W0) [e 99] (s0))) (by decide +kernel)
theorem extend_wrong2 : ¬Law { fns with extend := fun W new s => extend_ W new { s with mem := fun x => if x = s.inittab then [] else s.mem x } } := fun q => absurd (congrArg seen (extend_det q (W0) [e 99] (s0))) (by decide +kernel)
theorem extend_wrong3 : ¬Law { fns with extend := fun W => extend_ { W with realloc := fun p n => W.realloc p (n - 16) } } := fun q => absurd (congrArg seen (extend_det q (W0) [e 99] (s0))) (by decide +kernel)
theorem extend_wrong4 : ¬Law { fns with extend := fun W new s => match extend_ W new s with | .val a t => .val a { t with copy := s.copy } | r => r } := fun q => absurd (congrArg seen (extend_det q (W0) [e 99] (s0))) (by decide +kernel)
theorem extend_wrong5 : ¬Law { fns with extend := fun W new s => match extend_ W new s with | .val _ t => .val 0 t | r => r } := fun q => absurd (congrArg seen (extend_det q (W0 false) [e 99] (s0))) (by decide +kernel)
theorem extend_wrong6 : ¬Law { fns with extend := fun W new s => match extend_ W new { s with internal := none } with | .val a t => .val a { t with internal := s.internal } | r => r } := fun q => absurd (congrArg seen (extend_det q (W0) [e 99] (s0 (some 6)))) (by decide +kernel)
/-! ### PyImport_AppendInittab(): the initfunc is lost, the text of the other function, a name NULL is an empty one -/
theorem append_wrong1 : ¬Law { fns with append := fun W n _ => append_ W n none } := fun q => absurd (congrArg seen (append_det q (W0) (some [99]) (some 9) (s0))) (by decide +kernel)
theorem append_wrong2 : ¬Law { fns with append := fun W n f => extend_ W (match n with | some n => [⟨n, f⟩] | none => []) } := fun q => absurd (congrArg seen (append_det q (W0) (some [99]) (some 9) (s0 (some 6)))) (by decide +kernel)
theorem append_wrong3 : ¬Law { fns with append := fun W n f => append_ W (some (n.getD [])) f } := fun q => absurd (congrArg seen (append_det q (W0) none (some 9) (s0))) (by decide +kernel)
/-! ### init_builtin_modules_table(): the table itself and no copy, no place for the end, 0 when there is no memory -/
theorem init_wrong1 : ¬Law { fns with init := fun W s => ((init_ W s).1, { s with internal := some s.inittab, out := (init_ W s).2.out }) } := fun q => absurd (congrArg (fun r => see r.2) (init_det q (W0) (s0))) (by decide +kernel)
theorem init_wrong2 : ¬Law { fns with init := fun W => init_ { W with malloc := fun n => W.malloc (n - 16) } } := fun q => absurd (congrArg (fun r => see r.2) (init_det q (W0) (s0))) (by decide +kernel)
theorem init_wrong3 : ¬Law { fns with init := fun W s => (0, (init_ W s).2) } := fun q => absurd (congrArg Prod.fst (init_det q (W0 false) (s0))) (by decide +kernel)
/-! ### fini_builtin_modules_table(): the table stays, it is not freed, PyImport_Inittab is freed -/
theorem fini_wrong1 : ¬Law { fns with fini := fun W s => { fini_ W s with internal := s.internal } } := fun q => absurd (congrArg see (fini_det q (W0) (s0 (some 6)))) (by decide +kernel)
theorem fini_wrong2 : ¬Law { fns with fini := fun W s => { fini_ W s with out := s.out } } := fun q => absurd (congrArg see (fini_det q (W0) (s0 (some 6)))) (by decide +kernel)
theorem fini_wrong3 : ¬Law { fns with fini := fun W s => { s with internal := none, out := W.free (some s.inittab) s.out } } := fun q => absurd (congrArg see (fini_det q (W0) (s0 (some 6)))) (by decide +kernel)
/-! ### _PyImport_GetBuiltinModuleNames(): those without initfunc are left out, a failure ends the list, the order is turned round -/
theorem getNames_wrong1 : ¬Law { fns with getNames := fun W t => getNames_ W (t.filter fun e => e.init.isSome) } := fun q => absurd (getNames_det q (W0) [e 97, e 98 none] []) (by decide +kernel)
theorem getNames_wrong2 : ¬Law { fns with getNames := fun W t s => (some ((getNames_ W t s).1.getD []), (getNames_ W t s).2) } := fun q => absurd (getNames_det q (W0 true 2) [e 97] []) (by decide +kernel)
theorem getNames_wrong3 : ¬Law { fns with getNames := fun W t => getNames_ W t.reverse } := fun q => absurd (getNames_det q (W0) [e 97, e 98] []) (by decide +kernel)
end PyLean.CoreLibs.Imt.Wrong
