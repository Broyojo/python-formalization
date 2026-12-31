import PyLean.CoreLibs.Oat.Laws

/-! Each of these functions of Objects/object.c gives what its law says. -/

namespace PyLean.CoreLibs.Oat

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Gal (Made md ml)
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Wkr (bb sb wb w1 pb mb s1 opt_none opt_some)
open PyLean.CoreLibs.Uni (bf bf' ifc ifd)
open PyLean.CoreLibs.Cll (cut attempt_ Ev ev_gives ev_attempt)
open PyLean.CoreLibs.Tva (ok last)
open PyLean.CoreLibs.Osv (codes named named2 eqn)

section
variable {O E S α β : Type} {W : World O E S} {s : S} {y : Res E S β}
theorem codes_app (a b : String) : codes (a ++ b) = codes a ++ codes b := by simp [codes]
theorem raise_iff {c : String} {m m' : List Nat} (h : m = m') : Raised W c m s y ↔ Gives (raise_ W c m') s y := by subst h; exact md fun _ _ => gives_throw
theorem last' {f : Op E S Unit} {y : Res E S Unit} : Ask (f s) y (fun _ s => y = (.ok (), s)) ↔ Gives (op f) s y := ask_last
theorem isSome_ne {o : Option α} : o.isSome = true ↔ o ≠ none := by cases o <;> simp
theorem context_iff {v name : O} {e : E} {k : Bool × E → L E S β} {K : Bool → E → S → Prop} (h : ∀ b e s, K b e s ↔ Gives (k (b, e)) s y) : ContextAt W v name e s K ↔ Gives (context_ W v name e >>= k) s y := by
  unfold ContextAt context_
  refine wb ?_
  by_cases a : W.attrErr e s = false
  · rw [if_pos a]; exact Iff.trans ⟨fun g => g.1 (.inl a), fun g => ⟨fun _ => g, fun q => by rw [a] at q; cases q⟩⟩ (pb (h _ _ _))
  · rw [if_neg a]
    by_cases b : (W.errName e s).isSome = true ∨ (W.errObj e s).isSome = true
    · rw [if_pos b]
      have b' := b; rw [isSome_ne, isSome_ne] at b'
      exact Iff.trans ⟨fun g => g.1 (.inr b'), fun g => ⟨fun _ => g, fun _ p q => (b'.elim (absurd p) (absurd q))⟩⟩ (pb (h _ _ _))
    · rw [if_neg b]
      rw [isSome_ne, isSome_ne] at b
      have n1 : W.errName e s = none := Classical.byContradiction fun q => b (.inl q)
      have n2 : W.errObj e s = none := Classical.byContradiction fun q => b (.inr q)
      refine Iff.trans ⟨fun g => g.2 ((Bool.not_eq_false _).mp a) n1 n2, fun g => ⟨fun q => (q.elim (absurd · a) fun q => absurd q b), fun _ _ _ => g⟩⟩ ?_
      exact bb (try_iff (fun _ _ => pb (h _ _ _)) fun _ _ => bb (try_iff (fun _ _ => pb (h _ _ _)) fun _ _ => pb (h _ _ _)))
theorem leave_iff {v name : O} {e : E} : NamedAt W v name e s y ↔ Gives (leave_ W v name e) s y := context_iff fun _ _ _ => gives_throw
theorem missing_iff {tp v name : O} {t : String} : MissingAt W tp v name t s y ↔ Gives (missing_ W tp v name (codes t)) s y := by
  unfold MissingAt missing_
  refine w1 ?_
  rw [codes_app, codes_app]
  exact md fun _ _ => leave_iff
theorem noStr_iff {name : O} : NoStrAt W name s y ↔ Gives (raise_ W "TypeError" (codes "attribute name must be string, not '" ++ codes (cut 200 (W.tpName (W.typeOf name s) s)) ++ codes "'")) s y := raise_iff (by rw [codes_app, codes_app])
theorem slot_iff {v name : O} {f : Op E S O} {y : Res E S O} : SlotAt W v name (f s) y ↔ Gives (try_ f >>= fun r => match r with | .ok r => return r | .error e => leave_ W v name e) s y := try_iff (fun _ _ => leave_iff) fun _ _ => ok
theorem opt_iff' {v : O} {name : List Nat} {k : Option O → L E S β} {K : Option O → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : OptAt W v name s y K ↔ Gives (optString_ W v name >>= k) s y := by
  unfold OptAt optString_
  refine wb ?_
  cases W.getattr (W.typeOf v s) s with
  | none => exact (opt_none rfl).trans (bb (ask_iff fun _ _ => ask_iff h))
  | some f => exact (opt_some rfl).trans (bb (try_iff (fun e s => wb (by
      rw [ite_bind]; exact and_comm.trans (bf' Tva.throw_bind (pb (h _ _))))) fun _ _ => pb (h _ _)))
theorem some_iff {r : Option O} {y : Res E S Bool} : ((r = none → y = (.ok false, s)) ∧ (r ≠ none → y = (.ok true, s))) ↔ Gives (return r.isSome) s y := by
  cases r <;> simp <;> exact ok
theorem misuse_iff {f : String} {e : E} {y : Res E S Unit} : MisuseAt W f e s y ↔ Gives (misuse_ W f e) s y := by
  unfold MisuseAt misuse_
  rw [codes_app]
  exact sb (md fun _ _ => sb gives_throw)
theorem started {α γ : Type} {v : Option α} {x : Option γ} {A : γ → Prop} {B : Prop} {a : γ → L E S β} {b : L E S β} (h1 : ∀ e, A e ↔ Gives (a e) s y) (h2 : B ↔ Gives b s y) :
    ((∀ e, v = none → x = some e → A e) ∧ (v ≠ none ∨ x = none → B)) ↔ Gives (match v, x with | none, some e => a e | _, _ => b) s y := by
  cases v <;> cases x <;> simp [h1, h2]
theorem set_iff {v name : O} {value : Option O} {y : Res E S Unit} : SetAt W v name value s y ↔ Gives (set_ W v name value) s y := by
  unfold SetAt set_
  refine w1 (started (fun _ => misuse_iff) (bf' noStr_iff (eqn.trans (md fun name s => w1 ?_))))
  generalize W.typeOf v _ = tp
  cases W.setattro tp s with
  | some f => exact (opt_some rfl).trans last'
  | none =>
  refine (opt_none rfl).trans ?_
  cases W.setattr tp s with
  | some f => exact (opt_some rfl).trans (ask_iff fun _ _ => last')
  | none =>
  refine (opt_none rfl).trans ?_
  dsimp only
  generalize hh : (match value with | none => "del" | some _ => "assign to" : String) = how
  have e1 : ((value = none → ∀ h : String, h = "del" → h = how) ∧ (value ≠ none → ∀ h : String, h = "assign to" → h = how)) := by cases value <;> simp_all
  have e2 : (value = none → how = "del") ∧ (value ≠ none → how = "assign to") := by cases value <;> simp_all
  refine Iff.trans (b := ∀ what, (_ → what = "no attributes") → (_ → what = "only read-only attributes") → _) ⟨fun g => g how e2.1 e2.2, fun g h a b => by
    have : h = how := by by_cases q : value = none; exact e1.1 q h (a q); exact e1.2 q h (b q)
    subst this; exact g⟩ ?_
  simp only [Option.isNone_iff_eq_none]
  have a1 : codes "' object has no attributes (" = codes "' object has " ++ (codes "no attributes" ++ codes " (") := by rw [← codes_app, ← codes_app]; rfl
  have a2 : codes "' object has only read-only attributes (" = codes "' object has " ++ (codes "only read-only attributes" ++ codes " (") := by rw [← codes_app, ← codes_app]; rfl
  subst hh
  by_cases q : W.getattr tp s = none ∧ W.getattro tp s = none
  · rw [if_pos q]; exact Iff.trans ⟨fun g => g _ (fun _ => rfl) (absurd q), fun g w a _ => by rw [a q]; exact g⟩ (raise_iff (by simp only [codes_app, a1, a2, List.append_assoc]; cases value <;> rfl))
  · rw [if_neg q]; exact Iff.trans ⟨fun g => g _ (fun h => absurd h q) (fun _ => rfl), fun g w _ b => by rw [b q]; exact g⟩ (raise_iff (by simp only [codes_app, a1, a2, List.append_assoc]; cases value <;> rfl))
theorem setString_iff {v : O} {name : List Nat} {value : Option O} {y : Res E S Unit} : SetStringAt W v name value s y ↔ Gives (setString_ W v name value) s y := by
  unfold SetStringAt setString_
  refine w1 (started (fun _ => misuse_iff) ?_)
  cases W.setattr (W.typeOf v s) s with
  | some f => exact (opt_some rfl).trans last'
  | none => exact (opt_none rfl).trans (ask_iff fun _ _ => set_iff)
theorem dictPtr_iff {v : O} {p : Option Int} : DictPtrIs W v s p ↔ p = dictPtr_ W v s := by
  unfold DictPtrIs dictPtr_ varSize_ wrap
  refine Iff.trans ⟨fun g => g _ _ rfl rfl, fun g tp off a b => by subst a; subst b; exact g⟩ ?_
  dsimp only
  generalize W.typeOf v s = tp
  generalize W.dictOffset tp s = off
  have hn : (if W.size v s < 0 then -W.size v s else W.size v s) = ((W.size v s).natAbs : Int) := by split <;> omega
  rw [hn]
  generalize ((W.size v s).natAbs : Int) * W.itemSize tp s = n
  generalize W.basicSize tp s = b
  generalize W.addr v = a
  rcases Int.lt_trichotomy off 0 with h | h | h
  · rw [if_neg (by omega), if_pos h]
    constructor
    · intro g
      rw [g.2.2 h (b + n + 7 - (b + n + 7) % 8) (b + n) rfl (by omega) (by omega) (by omega)]
      congr 1; omega
    · rintro rfl
      refine ⟨by omega, by omega, ?_⟩
      rintro _ e u rfl h1 h2 h3
      congr 1; omega
  · rw [if_pos h]; exact ⟨fun g => g.1 h, fun g => ⟨fun _ => g, by omega, by omega⟩⟩
  · rw [if_neg (by omega), if_neg (by omega)]
    exact ⟨fun g => g.2.1 h, fun g => ⟨by omega, fun _ => g, by omega⟩⟩
theorem stored_iff {tp v name : O} {f : Op E S Unit} {y : Res E S Unit} : StoredAt W tp v name (f s) y ↔ Gives (keyCheck_ W tp v name f) s y := try_iff (fun _ _ => w1 (bf missing_iff gives_throw)) fun _ _ => ok
theorem store_iff {tp v name : O} {value dict descr : Option O} {y : Res E S Unit} : StoreAt W tp v name value dict descr s y ↔ Gives (match dict with
      | some d => keyCheck_ W tp v name (match value with | none => W.dictDel d name | some x => W.dictSet d name x)
      | none => withS fun s =>
        if W.inlineValues tp s = true then keyCheck_ W tp v name (W.storeInline v name value)
        else match (if W.managedDict tp s = true then some (W.managedPtr v s) else dictPtr_ W v s) with
          | some p => keyCheck_ W tp v name (W.dictPtrSet tp v p name value)
          | none => match descr with
            | some _ => raise_ W "AttributeError" (codes "'" ++ codes (cut 100 (W.tpName tp s)) ++ codes "' object attribute '" ++ W.chars name s ++ codes "' is read-only")
            | none => missing_ W tp v name (if W.genericSetattro tp s = true then codes "' and no __dict__ for setting new attributes" else codes "'")) s y := by
  unfold StoreAt
  cases dict with
  | some d =>
    refine (opt_some rfl).trans ?_
    cases value with
    | none => exact (opt_none rfl).trans stored_iff
    | some x => exact (opt_some rfl).trans stored_iff
  | none =>
    refine (opt_none rfl).trans (w1 (bf stored_iff ?_))
    have key {A : Option Int → Prop} : (∀ p, (W.managedDict tp s = true → p = some (W.managedPtr v s)) → (W.managedDict tp s = false → DictPtrIs W v s p) → A p) ↔ A (if W.managedDict tp s = true then some (W.managedPtr v s) else dictPtr_ W v s) := by
      cases W.managedDict tp s
      · simp only [dictPtr_iff]; simp
      · simp
    refine key.trans ?_
    cases (if W.managedDict tp s = true then some (W.managedPtr v s) else dictPtr_ W v s) with
    | some p => exact (opt_some rfl).trans stored_iff
    | none =>
      refine (opt_none rfl).trans ?_
      cases descr with
      | some d => exact (opt_some rfl).trans (raise_iff (by simp only [codes_app, List.append_assoc]))
      | none =>
        refine (opt_none rfl).trans ?_
        cases W.genericSetattro tp s <;> simp [missing_iff]
theorem desc_iff {f : Option (O → O → Option O → Op E S Unit)} {d v : O} {x : Option O} {A : Prop} {p : L E S Unit} {y : Res E S Unit} (h : A ↔ Gives p s y) : Opt f A (fun f => Ask (f d v x s) y fun _ s => y = (.ok (), s)) ↔ Gives (match f with | some f => op (f d v x) | none => p) s y := by
  cases f with
  | none => exact (opt_none rfl).trans h
  | some f => exact (opt_some rfl).trans last'
theorem some_eq {a : Option α} {t : S} {y : Res E S Bool} : ((a = none → y = (.ok false, t)) ∧ (a ≠ none → y = (.ok true, t))) ↔ y = (.ok a.isSome, t) := by cases a <;> simp
theorem genericSet_iff {v name : O} {value dict : Option O} {y : Res E S Unit} : GenericSetAt W v name value dict s y ↔ Gives (genericSetDict_ W v name value dict) s y := by
  unfold GenericSetAt genericSetDict_
  refine w1 (bf' noStr_iff (eqn.trans ?_))
  generalize W.typeOf v s = tp
  by_cases r : W.isReady tp s = false
  · rw [if_pos r]; refine Iff.trans ⟨fun g => g.2 r, fun g => ⟨fun q => (by rw [r] at q; cases q), fun _ => g⟩⟩ (ask_iff fun _ s => md fun descr s => ?_)
    cases descr with
    | none => exact (opt_none rfl).trans store_iff
    | some d => exact (opt_some rfl).trans (w1 (desc_iff store_iff))
  · rw [if_neg r]; refine Iff.trans ⟨fun g => g.1 ((Bool.not_eq_false _).mp r), fun g => ⟨fun _ => g, fun q => absurd q r⟩⟩ (pb (md fun descr s => ?_))
    cases descr with
    | none => exact (opt_none rfl).trans store_iff
    | some d => exact (opt_some rfl).trans (w1 (desc_iff store_iff))
theorem quiet_run {p : L E S Bool} {m : String} {r y : Res E S Bool} : Gives p s r → (Gives (quiet_ W p m) s y ↔ match r with | (.ok b, s) => y = (.ok b, s) | (.error e, s) => y = (.ok false, W.unraisable e m s)) := fun h => by
  refine (Iff.trans ev_attempt ev_gives).symm.trans ?_
  refine Iff.trans ⟨fun ⟨r', g, k⟩ => by cases gives_one g h; exact ev_gives.1 k, fun k => ⟨r, h, ev_gives.2 k⟩⟩ (b := Gives (match r.1 with | .ok b => return b | .error e => (step (W.unraisable e m) >>= fun _ => return false)) r.2 y) ?_
  rcases r with ⟨e | b, t⟩
  · exact Iff.symm (sb (k := fun _ => pure false) ok)
  · exact ok.symm
end

theorem law : Law fns where
  getString W v name s y := by
    refine w1 ?_
    cases W.getattr (W.typeOf v s) s with
    | none => exact (opt_none rfl).trans (ask_iff fun _ _ => ask_last)
    | some f => exact (opt_some rfl).trans ask_last
  hasStringE W v name s y := opt_iff' fun _ _ => some_iff
  hasString W v name s y := by
    refine named2.trans ?_
    have g : ∀ r, OptAt W v name s r (fun a s => r = (.ok a.isSome, s)) ↔ Gives (hasStringE_ W v name) s r := fun r => opt_iff' fun _ _ => ok
    show _ ↔ Gives (quiet_ W _ _) s y
    unfold OptAt at g
    cases h : W.getattr (W.typeOf v s) s with
    | none =>
      simp only [h, opt_none rfl] at g ⊢
      rcases h1 : W.fromString name s with ⟨e | n, t⟩
      · exact (quiet_run ((g (.error (.out e), t)).1 (by rw [h1]; exact rfl))).symm
      · rcases h2 : W.optAttr v n t with ⟨e | a, t'⟩
        · refine Iff.trans ?_ (quiet_run ((g (.error (.out e), t')).1 (by rw [h1]; show Ask (W.optAttr v n t) _ _; rw [h2]; exact rfl))).symm
          show Try (W.optAttr v n t) _ _ ↔ _; rw [h2]; exact Iff.rfl
        · refine Iff.trans ?_ (quiet_run ((g (.ok a.isSome, t')).1 (by rw [h1]; show Ask (W.optAttr v n t) _ _; rw [h2]; exact rfl))).symm
          show Try (W.optAttr v n t) _ _ ↔ _; rw [h2]; exact some_eq
    | some f =>
      simp only [h, opt_some rfl] at g ⊢
      rcases h1 : f v name s with ⟨e | a, t⟩
      · cases h2 : W.attrErr e t with
        | true =>
          refine Iff.trans ?_ (quiet_run ((g (.ok false, t)).1 (by rw [h1]; exact ⟨fun _ => rfl, fun q => (by rw [h2] at q; cases q)⟩))).symm
          show (_ ∧ _) ↔ _; rw [h2]; simp
        | false =>
          refine Iff.trans ?_ (quiet_run ((g (.error (.out e), t)).1 (by rw [h1]; exact ⟨fun q => (by rw [h2] at q; cases q), fun _ => rfl⟩))).symm
          show (_ ∧ _) ↔ _; rw [h2]; simp
      · exact (quiet_run ((g (.ok true, t)).1 (by rw [h1]; exact rfl))).symm
  setString _ _ _ _ _ _ := setString_iff
  delString _ _ _ _ _ := setString_iff
  getId W v name s y := ask_iff fun _ _ => ask_last
  context W v name e s y := last (context_iff fun _ _ _ => ok)
  getStackRef W v name s y := by
    refine w1 (bf' noStr_iff (eqn.trans (bf slot_iff ?_)))
    generalize W.typeOf v s = tp
    cases W.getattro tp s with
    | some f => exact (opt_some rfl).trans slot_iff
    | none =>
      refine (opt_none rfl).trans ?_
      cases W.getattr tp s with
      | some f => exact (opt_some rfl).trans (ask_iff fun _ _ => slot_iff)
      | none => exact (opt_none rfl).trans missing_iff
  optString W v name s y := last (opt_iff' fun _ _ => ok)
  hasE W v name s y := ask_iff fun _ _ => some_iff
  has W v name s y := by
    have g : ∀ r, Ask (W.optAttr v name s) r (fun a s => r = (.ok a.isSome, s)) ↔ Gives (hasE_ W v name) s r := fun r => ask_iff fun _ _ => ok
    show _ ↔ Gives (quiet_ W _ _) s y
    rcases h : W.optAttr v name s with ⟨e | a, t⟩
    · exact (quiet_run ((g (.error (.out e), t)).1 (by rw [h]; exact rfl))).symm
    · refine Iff.trans ?_ (quiet_run ((g (.ok a.isSome, t)).1 (by rw [h]; exact rfl))).symm
      cases a <;> simp [Try]
  set _ _ _ _ _ _ := set_iff
  del _ _ _ _ _ := set_iff
  dictPtr _ _ _ _ := dictPtr_iff
  genericGet _ _ _ _ _ := ask_last
  genericSetDict _ _ _ _ _ _ _ := genericSet_iff
  genericSet _ _ _ _ _ _ := genericSet_iff
  setDict W v value c s y := opt_iff (raise_iff rfl) fun _ => last'
  weakPtr W v s p := by
    show _ ↔ p = weakPtr_ W v s
    unfold weakPtr_ wrap
    split
    · next h => exact ⟨fun g => g.1 h, fun g => ⟨fun _ => g, fun q => absurd h q⟩⟩
    · next h => exact ⟨fun g => g.2 h, fun g => ⟨fun q => absurd q h, fun _ => g⟩⟩
end PyLean.CoreLibs.Oat
