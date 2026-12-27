import PyLean.TextLibs.Ta.ProcBack

/-!
What the bodies of Ta/Num.lean, Ta/Head.lean and Ta/Proc.lean leave out of their results: the member after an exception in `_proc_builtin` and `_proc_sparse` (Lib/tarfile.py:1460-1535), whether `itn` gives a bytearray (:192-219), and the defaults of `tobuf` (:1098). Each body here is proven to give the same as the one there.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Ret Err run_iff tries_bind tries_pure tries_raise tries_ite)

section
variable {U F : Type} (W : RW U)
/-- `self._apply_pax_info(tarfile.pax_headers, ...)`: the attributes that were set before an exception stay set. -/
def applyIn : M (TI F × (Tar × U)) Unit := fun s => let r := applyPax W.txt s.2.1.pax s.1; (r.1, r.2, s.2)
/-- `_proc_builtin` (:1460-1480) with the member as state -/
def builtinM : M (TI F × (Tar × U)) Unit := do
  let p ← low (low W.tell)
  set_ fun t => { t with offsetData := p }
  let t ← self_
  let o ← if hasData t = true then (do let b ← lift (block t.size); pure (p + b)) else pure p
  low (set_ fun s => { s with offset := o })
  applyIn W
  set_ fun t => if isdir t = true then { t with name := rstrip [47] t.name } else t
/-- `_proc_sparse` (:1509-1535) with the member as state -/
def sparseM (fuel : Nat) : M (TI F × (Tar × U)) Unit := do
  match (← self_).structs with
  | none => raise (.named "AttributeError" "'tarfile.TarInfo' object has no attribute '_sparse_structs'")
  | some (l, ext, orig) => do
    set_ fun t => { t with structs := none }
    let l ← low (loopM (extPass W) (fuel + 1) (l, ext))
    set_ fun t => { t with sparse := some l }
    let p ← low (low W.tell)
    set_ fun t => { t with offsetData := p }
    let b ← lift (block (← self_).size)
    low (set_ fun s => { s with offset := p + b })
    set_ fun t => { t with size := orig }
/-- The method as the caller sees it: the member itself, if there is no exception -/
def asResult (m : M (TI F × (Tar × U)) Unit) (t : TI F) : TM U (TI F) := fun s => match m (t, s) with
  | (.ok _, t, s) => (.ok t, s)
  | (.error e, _, s) => (.error e, s)
/-- `_proc_builtin` leaves the member with offset_data once tell has answered; an exception of _apply_pax_info leaves the attributes that it had set. -/
def BuiltinLeft (h : PyExc → TI F → Tar × U → Prop) (t : TI F) (s : Tar × U) (k : TI F → Tar × U → Prop) : Prop :=
  Out (fun e s => h e t s) W.tell s fun p s =>
    let t := { t with offsetData := p }
    let done := fun (o : Int) => let r := applyPax W.txt s.1.pax t
      match r.1 with
      | .error e => h e r.2 ({ s.1 with offset := o }, s.2)
      | .ok _ => k (if r.2.type = [53] then { r.2 with name := rstrip [47] r.2.name } else r.2) ({ s.1 with offset := o }, s.2)
    if hasData t = true then (match block t.size with | .error e => h e t s | .ok b => done (p + b)) else done p
/-- `_proc_sparse` takes `_sparse_structs` away before it reads; `sparse` is set before tell is asked, and offset_data before the size is looked at; size is the last. -/
def SparseLeft (fuel : Nat) (h : PyExc → TI F → Tar × U → Prop) (t : TI F) (s : Tar × U) (k : TI F → Tar × U → Prop) : Prop :=
  match t.structs with
  | none => h (.named "AttributeError" "'tarfile.TarInfo' object has no attribute '_sparse_structs'") t s
  | some (l, ext, orig) =>
    let t := { t with structs := none }
    Tries (loopM (extPass W) (fuel + 1) (l, ext) s) (fun l s =>
      let t := { t with sparse := some l }
      Out (fun e s => h e t s) W.tell s fun p s =>
        let t := { t with offsetData := p }
        match block t.size with
        | .error e => h e t s
        | .ok b => k { t with size := orig } ({ s.1 with offset := p + b }, s.2)) fun e s => h e t s
end
/-- `itn` with what it gives: true for a bytearray, false for bytes -/
def itnObj (n : Num) (digits : Nat) (format : Int) : Py (Bool × B) := do
  let n ← n.toInt
  if 0 ≤ n ∧ n < 8 ^ (digits - 1) then return (false, oct (digits - 1) n.toNat ++ [0])
  else if format = 1 ∧ -256 ^ (digits - 1) ≤ n ∧ n < 256 ^ (digits - 1) then
    let (s, n) := if 0 ≤ n then (([128] : B), n) else ([255], 256 ^ digits + n)
    return (true, gnuGo (digits - 1) n s)
  else .error tooBig
/-- `tobuf()` with the defaults of its arguments (:1098); `encoding` is the ENCODING of the module. -/
def tobufDefault {F : Type} (W : Txt) (encoding : T) (t : TI F) : Py B := tobuf W t 2 encoding surT

section
variable {U F : Type} {W : RW U}
theorem tries_applyIn {s : TI F × (Tar × U)} {k : Unit → TI F × (Tar × U) → Prop} {h : PyExc → TI F × (Tar × U) → Prop} : Tries (applyIn W s) k h ↔ match (applyPax W.txt s.2.1.pax s.1).1 with
    | .error e => h e ((applyPax W.txt s.2.1.pax s.1).2, s.2)
    | .ok _ => k () ((applyPax W.txt s.2.1.pax s.1).2, s.2) := by
  unfold applyIn; dsimp only; rcases (applyPax W.txt s.2.1.pax s.1) with ⟨e | a, t⟩
  · exact tries_error _ _ _ _
  · exact tries_ok _ _ _ _
theorem builtin_left {t : TI F} {s : Tar × U} {k : TI F → Tar × U → Prop} {h : PyExc → TI F → Tar × U → Prop} : Tries (builtinM W (t, s)) (fun _ s => k s.1 s.2) (fun e s => h e s.1 s.2) ↔ BuiltinLeft W h t s k := by
  unfold builtinM BuiltinLeft; pushO [tries_applyIn, Val, isdir, decide_eq_true_eq]
  refine tries_congr (fun p u => ?_) fun _ _ => Iff.rfl
  refine ite_iff ?_ ?_
  · cases block t.size with
    | error e => exact Iff.rfl
    | ok b => dsimp only; cases (applyPax W.txt s.1.pax { t with offsetData := p }).1 <;> exact Iff.rfl
  · cases (applyPax W.txt s.1.pax { t with offsetData := p }).1 <;> exact Iff.rfl
theorem sparse_left {fuel : Nat} {t : TI F} {s : Tar × U} {k : TI F → Tar × U → Prop} {h : PyExc → TI F → Tar × U → Prop} : Tries (sparseM W fuel (t, s)) (fun _ s => k s.1 s.2) (fun e s => h e s.1 s.2) ↔ SparseLeft W fuel h t s k := by
  unfold sparseM SparseLeft; rw [tries_bind, tries_self]; dsimp only
  rcases t.structs with _ | ⟨l, ext, orig⟩
  · exact tries_raise
  · dsimp only; pushO [Val]
    refine tries_congr (fun l s => tries_congr (fun p u => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
    cases block t.size <;> exact Iff.rfl
theorem tries_eq {S α : Type} {x y : Except PyExc α × S} (H : ∀ k h, Tries x k h ↔ Tries y k h) : x = y := by
  have := (H (fun a s => y = (.ok a, s)) (fun e s => y = (.error e, s)))
  rcases x with ⟨e | a, s⟩ <;> rcases y with ⟨e' | a', s'⟩ <;> simp only [tries_ok, tries_error] at this <;> exact (this.2 trivial).symm
theorem tries_asResult {m : M (TI F × (Tar × U)) Unit} {t : TI F} {s : Tar × U} {k : TI F → Tar × U → Prop} {h : PyExc → Tar × U → Prop} : Tries (asResult m t s) k h ↔ Tries (m (t, s)) (fun _ s => k s.1 s.2) fun e s => h e s.2 := by
  unfold asResult; rcases m (t, s) with ⟨e | a, t, s⟩
  · rw [tries_error, tries_error]
  · rw [tries_ok, tries_ok]
theorem builtin_same {t : TI F} : procBuiltin W t = asResult (builtinM W) t := by
  funext s; refine tries_eq fun k h => ?_
  rw [tries_asResult, builtin_left (h := fun e _ s => h e s)]
  unfold procBuiltin BuiltinLeft applied; pushO [Val, isdir, decide_eq_true_eq]
  refine tries_congr (fun p u => ?_) fun _ _ => Iff.rfl
  refine ite_iff ?_ ?_
  · cases block t.size with
    | error e => exact Iff.rfl
    | ok b => dsimp only; rcases (applyPax W.txt s.1.pax { t with offsetData := p }) with ⟨e | a, n⟩ <;> exact Iff.rfl
  · rcases (applyPax W.txt s.1.pax { t with offsetData := p }) with ⟨e | a, n⟩ <;> exact Iff.rfl
theorem sparse_same {fuel : Nat} {t : TI F} : procSparse W fuel t = asResult (sparseM W fuel) t := by
  funext s; refine tries_eq fun k h => ?_
  rw [tries_asResult, sparse_left (h := fun e _ s => h e s)]
  unfold procSparse SparseLeft
  rcases t.structs with _ | ⟨l, ext, orig⟩
  · exact tries_raise
  · pushO [Val]
    refine tries_congr (fun l s => tries_congr (fun p u => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
    cases block t.size <;> exact Iff.rfl
theorem itn_same {n : Num} {d : Nat} {f : Int} : itn n d f = (itnObj n d f).map (·.2) := by
  unfold itn itnObj; cases n.toInt with
  | error e => rfl
  | ok n => simp only [Bind.bind, Except.bind]; repeat' split
            all_goals rfl
def BuiltinLeftSpec (W : RW U) (f : Unit → M (TI F × (Tar × U)) Unit) : Prop := Only (fun _ s R => BuiltinLeft W (fun e t s => Err R e (t, s)) s.1 s.2 fun t s => Ret R () (t, s)) f
def SparseLeftSpec (W : RW U) (f : Nat → M (TI F × (Tar × U)) Unit) : Prop := Only (fun n s R => SparseLeft W n (fun e t s => Err R e (t, s)) s.1 s.2 fun t s => Ret R () (t, s)) f
theorem builtinLeft_spec : BuiltinLeftSpec (F := F) W fun _ => builtinM W := fun _ _ R => by rw [run_iff]; exact (builtin_left (h := fun e t s => Err R e (t, s)) (k := fun t s => Ret R () (t, s))).symm
theorem sparseLeft_spec : SparseLeftSpec (F := F) W fun n => sparseM W n := fun _ _ R => by rw [run_iff]; exact (sparse_left (h := fun e t s => Err R e (t, s)) (k := fun t s => Ret R () (t, s))).symm
end
/-- `itn` with the type of what it gives, for two digits or more -/
def ItnObjSpec (f : Num → Nat → Int → Py (Bool × B)) : Prop := ∀ n d g, (f n d g).map (·.2) = itn n d g ∧ ∀ r, f n d g = .ok r → ∃ v, n.toInt = .ok v ∧ (r.1 = true ↔ ¬(0 ≤ v ∧ v < 8 ^ (d - 1)))
theorem itnObj_spec : ItnObjSpec itnObj := fun n d g => ⟨itn_same.symm, fun r => by
  unfold itnObj; cases n.toInt with
  | error e => intro h; exact nomatch h
  | ok v =>
    simp only [Bind.bind, Except.bind]
    split
    · rename_i c; intro h; cases h; exact ⟨v, rfl, by simp [c]⟩
    · rename_i c; split
      · intro h; cases h; exact ⟨v, rfl, by simp only [true_iff]; exact c⟩
      · intro h; exact nomatch h⟩
end PyLean.TextLibs.Ta
