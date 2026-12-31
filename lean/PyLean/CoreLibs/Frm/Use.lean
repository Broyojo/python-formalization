import PyLean.CoreLibs.Frm.Proofs

/-! The laws leave one answer: a function that has the law gives what the mirror gives, for every argument and state. -/

namespace PyLean.CoreLibs.Frm
open PyLean.CoreLibs.Flp (Exc T cs num)

variable {F : Fns} (q : Law F) {O S : Type} [DecidableEq O]
theorem bool_eq {a b : Bool} {P : Prop} (h : a = true ↔ P) (h' : b = true ↔ P) : a = b := by cases a <;> cases b <;> simp_all
theorem locals_det {W : World O S} {o : O} {s : St O S} {y y' : Except (Exc O) (Loc O) × St O S} (h : Locals W o s y) (h' : Locals W o s y') : y = y' :=
  (Classical.em (Proxied W (s.of o) s)).elim (fun p => (h.1 p).trans (h'.1 p).symm) fun p => by
    cases e : (s.of o).locals with
    | none => exact ((h.2 p).2 e).trans ((h'.2 p).2 e).symm
    | some d => exact ((h.2 p).1 d e).trans ((h'.2 p).1 d e).symm
theorem split_first (P : O → Prop) : ∀ l : List O, (∀ f ∈ l, P f) ∨ ∃ l1 f l2, l = l1 ++ f :: l2 ∧ (∀ g ∈ l1, P g) ∧ ¬P f := by
  intro l; induction l with
  | nil => exact .inl fun _ h => nomatch h
  | cons f l ih =>
    exact (Classical.em (P f)).elim (fun h => ih.elim (fun a => .inl fun g hg => (List.mem_cons.1 hg).elim (fun e => e ▸ h) (a g)) fun ⟨l1, g, l2, e, a, b⟩ => .inr ⟨f :: l1, g, l2, by rw [e]; rfl, fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ h) (a x), b⟩) fun h => .inr ⟨[], f, l, rfl, (fun _ h => nomatch h), h⟩
theorem back_det {α : Type} {W : World O S} {o : O} {s : St O S} {y y' : Except (Exc O) α × St O S} {K : Option O → α} (h : Back W o s y K) (h' : Back W o s y' K) : y = y' := by
  cases e : (s.objs o).back with
  | some b => exact (h.1 b e).trans (h'.1 b e).symm
  | none =>
    rcases split_first (fun f => Unshown W f s) (W.prevs (s.objs o).frame) with a | ⟨l1, f, l2, a, b, c⟩
    · exact ((h.2 e).1 a).trans ((h'.2 e).1 a).symm
    · exact ((h.2 e).2 l1 f l2 a b c).trans ((h'.2 e).2 l1 f l2 a b c).symm
theorem named_det {W : World O S} {o name : O} {s : St O S} {y y' : Except (Exc O) O × St O S} (h : Named W o name s y) (h' : Named W o name s y') : y = y' := by
  by_cases c : ∃ (i : Nat) (n : O), (W.names (s.of o).code)[i]? = some n ∧ W.text n = W.text name
  · obtain ⟨i, hi⟩ := c
    have least : ∀ n : Nat, (∃ x, (W.names (s.of o).code)[n]? = some x ∧ W.text x = W.text name) → ∃ i : Nat, (∃ x, (W.names (s.of o).code)[i]? = some x ∧ W.text x = W.text name) ∧ ∀ j, j < i → ¬∃ x, (W.names (s.of o).code)[j]? = some x ∧ W.text x = W.text name := by
      intro n; induction n using Nat.strongRecOn with
      | _ n ih => intro h; exact (Classical.em (∃ j, j < n ∧ ∃ x, (W.names (s.of o).code)[j]? = some x ∧ W.text x = W.text name)).elim (fun ⟨j, a, b⟩ => ih j a b) fun c => ⟨n, h, fun j a b => c ⟨j, a, b⟩⟩
    obtain ⟨i, ⟨n, a, b⟩, c⟩ := least i hi
    have m := h.2 i n a b fun j m hj hm e => c j hj ⟨m, hm, e⟩
    have m' := h'.2 i n a b fun j m hj hm e => c j hj ⟨m, hm, e⟩
    cases e : found W (s.of o) i s with
    | none => exact (m.1 e).trans (m'.1 e).symm
    | some v => exact (m.2 v e).trans (m'.2 v e).symm
  · have a : ∀ n ∈ W.names (s.of o).code, W.text n ≠ W.text name := fun n hn e => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hn; exact c ⟨i, n, hi, e⟩
    exact (h.1 a).trans (h'.1 a).symm
include q
section
variable (W : World O S) (o : O) (s : St O S)
theorem hasHidden_det : F.hasHidden W o s = hasHidden_ W o s := bool_eq (q.hasHidden W o s) (law.hasHidden W o s)
theorem localsGet_det : F.localsGet W o s = localsGet_ W o s := locals_det (q.localsGet W o s) (law.localsGet W o s)
theorem cLocals_det : F.cLocals W o s = cLocals_ W o s := locals_det (q.cLocals W o s) (law.cLocals W o s)
theorem getLocals_det : F.getLocals W o s = getLocals_ W o s :=
  (Classical.em (Proxied W (s.ifr o) s)).elim (fun p => ((q.getLocals W o s).1 p).trans ((law.getLocals W o s).1 p).symm) fun p => by
    cases e : (s.ifr o).locals with
    | none => exact (((q.getLocals W o s).2 p).2 e).trans (((law.getLocals W o s).2 p).2 e).symm
    | some d => exact (((q.getLocals W o s).2 p).1 d e).trans (((law.getLocals W o s).2 p).1 d e).symm
theorem lastiGet_det : F.lastiGet o s = lastiGet_ o s := (Int.lt_or_le (s.of o).lasti 0).elim (fun h => ((q.lastiGet o s).1 h).trans ((law.lastiGet o s).1 h).symm) fun h => ((q.lastiGet o s).2 h).trans ((law.lastiGet o s).2 h).symm
theorem getLasti_det : F.getLasti o s = getLasti_ o s := (Int.lt_or_le (s.of o).lasti 0).elim (fun h => ((q.getLasti o s).1 h).trans ((law.getLasti o s).1 h).symm) fun h => ((q.getLasti o s).2 h).trans ((law.getLasti o s).2 h).symm
theorem generatorGet_det : F.generatorGet W o s = generatorGet_ W o s := (Decidable.em ((s.of o).owner = 1)).elim (fun h => ((q.generatorGet W o s).1 h).trans ((law.generatorGet W o s).1 h).symm) fun h => ((q.generatorGet W o s).2 h).trans ((law.generatorGet W o s).2 h).symm
theorem cGenerator_det : F.cGenerator W o s = cGenerator_ W o s := (Decidable.em ((s.of o).owner = 1)).elim (fun h => ((q.cGenerator W o s).1 h).trans ((law.cGenerator W o s).1 h).symm) fun h => ((q.cGenerator W o s).2 h).trans ((law.cGenerator W o s).2 h).symm
theorem getBack_det : F.getBack W o s = getBack_ W o s := back_det (q.getBack W o s) (law.getBack W o s)
theorem backGet_det : F.backGet W o s = backGet_ W o s := back_det (q.backGet W o s) (law.backGet W o s)
theorem isEntry_det : F.isEntry W o s = isEntry_ W o s := bool_eq (q.isEntry W o s) (law.isEntry W o s)
theorem isSuspended_det : F.isSuspended o s = isSuspended_ o s := bool_eq (q.isSuspended o s) (law.isSuspended o s)
theorem traceSet_det (v : Option O) : F.traceSet W o v s = traceSet_ W o v s := by
  have a := q.traceSet W o v s; have b := law.traceSet W o v s
  cases v with
  | none => exact (a.1 (.inl rfl)).trans (b.1 (.inl rfl)).symm
  | some t =>
    by_cases h : t = W.none
    · subst h; exact (a.1 (.inr rfl)).trans (b.1 (.inr rfl)).symm
    · have a := a.2 t rfl h; have b := b.2 t rfl h
      by_cases h : (s.objs o).trace = some t
      · exact (a.1 h).trans (b.1 h).symm
      · cases k : (s.objs o).opcodes
        · exact ((a.2 h).1 k).trans ((b.2 h).1 k).symm
        · exact ((a.2 h).2 k).trans ((b.2 h).2 k).symm
theorem opcodesGet_det : F.opcodesGet W o s = opcodesGet_ W o s := by
  cases k : (s.objs o).opcodes
  · exact ((q.opcodesGet W o s).2 k).trans ((law.opcodesGet W o s).2 k).symm
  · exact ((q.opcodesGet W o s).1 k).trans ((law.opcodesGet W o s).1 k).symm
theorem opcodesSet_det (v : O) (tf : W.true ≠ W.false) : F.opcodesSet W o v s = opcodesSet_ W o v s := by
  have a := q.opcodesSet W o v s tf; have b := law.opcodesSet W o v s tf
  by_cases h : v = W.true
  · by_cases k : (s.objs o).trace = none
    · exact ((a.2.2 h).1 k).trans ((b.2.2 h).1 k).symm
    · exact ((a.2.2 h).2 k).trans ((b.2.2 h).2 k).symm
  · by_cases k : v = W.false
    · exact (a.2.1 k).trans (b.2.1 k).symm
    · exact (a.1 h k).trans (b.1 h k).symm
theorem tpClear_det : F.tpClear o s = tpClear_ o s := by
  obtain ⟨l, a, b, c⟩ := q.tpClear o s
  obtain ⟨l', a', b', c'⟩ := law.tpClear o s
  have : l = l' := by
    apply List.ext_getElem?; intro j
    by_cases h : j < l.length
    · have h' : j < l'.length := by omega
      by_cases k : j < (s.of o).sp.getD 0
      · exact ((c j h).1 k).trans ((c' j h').1 k).symm
      · exact ((c j h).2 (by omega)).trans ((c' j h').2 (by omega)).symm
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  subst this; exact a.trans a'.symm
/-- gi_frame_state is one of the six states. -/
theorem clear_det (g : (s.of o).gstate ≤ 5) : F.clear W o s = clear_ W o s := by
  obtain ⟨a1, a2, a3⟩ := q.clear W o s
  obtain ⟨b1, b2, b3⟩ := law.clear W o s
  by_cases h : (s.of o).owner = 0
  · exact (a1 (.inl h)).trans (b1 (.inl h)).symm
  · by_cases k : (s.of o).owner = 1
    · by_cases g4 : (s.of o).gstate = 4
      · exact (a1 (.inr ⟨k, g4⟩)).trans (b1 (.inr ⟨k, g4⟩)).symm
      by_cases g0 : (s.of o).gstate = 0
      · exact ((a2 k).2.1 g0).trans ((b2 k).2.1 g0).symm
      by_cases g5 : (s.of o).gstate = 5
      · exact ((a2 k).2.2 g5).trans ((b2 k).2.2 g5).symm
      exact ((a2 k).1 (by omega)).trans ((b2 k).1 (by omega)).symm
    · refine (a3 h k).trans ?_
      rw [tpClear_det q]; exact (b3 h k).symm
theorem initVars_det : F.initVars W o s = initVars_ W o s := by
  obtain ⟨a, b⟩ := q.initVars W o s
  obtain ⟨a', b'⟩ := law.initVars W o s
  by_cases h : ∃ c, Uncopied W (s.ifr o) c
  · obtain ⟨c, h⟩ := h
    obtain ⟨l, x, y, z⟩ := b c h
    obtain ⟨l', x', y', z'⟩ := b' c h
    have : l = l' := by
      apply List.ext_getElem?; intro j
      by_cases h : j < (s.ifr o).fast.length
      · by_cases k : (W.names (s.ifr o).code).length - W.nfree (s.ifr o).code ≤ j ∧ j - ((W.names (s.ifr o).code).length - W.nfree (s.ifr o).code) < min (W.nfree (s.ifr o).code) c.length
        · exact ((z j h).1 k.1 k.2).trans ((z' j h).1 k.1 k.2).symm
        · exact ((z j h).2 k).trans ((z' j h).2 k).symm
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    subst this; exact x.trans x'.symm
  · exact (a fun c hc => h ⟨c, hc⟩).trans (a' fun c hc => h ⟨c, hc⟩).symm
theorem getVar_det (i : Nat) : F.getVar W o i s = getVar_ W o i s := by
  obtain ⟨a, b⟩ := q.getVar W o i s
  obtain ⟨a', b'⟩ := law.getVar W o i s
  show _ = fns.getVar W o i s
  cases h : F.getVar W o i s with
  | none => exact (a'.2 (a.1 h)).symm
  | some v => cases h' : fns.getVar W o i s with
    | none => rw [a.2 (a'.1 h')] at h; cases h
    | some v' => rw [b v h, b' v' h']
theorem getVarNamed_det (name : O) : F.getVarNamed W o name s = getVarNamed_ W o name s := by
  obtain ⟨a, b⟩ := q.getVarNamed W o name s
  obtain ⟨a', b'⟩ := law.getVarNamed W o name s
  cases h : W.isStr name
  · exact (a h).trans (a' h).symm
  · have b := b h; rw [initVars_det q] at b; exact named_det b (b' h)
theorem getVarString_det (b : List Nat) : F.getVarString W o b s = getVarString_ W o b s := by
  rw [q.getVarString]; refine Eq.trans ?_ (law.getVarString W o b s).symm
  congr; funext n s; exact getVarNamed_det q W o s n
end
theorem explain_det {to : Int} (h : 0 < to) (k : 1 ≤ to % 8 ∧ to % 8 ≤ 5) : F.explain to = explain_ to := by
  obtain ⟨_, _, a⟩ := q.explain to
  obtain ⟨_, _, b⟩ := law.explain to
  have a := a h; have b := b h
  have : to % 8 = 1 ∨ to % 8 = 2 ∨ to % 8 = 3 ∨ to % 8 = 4 ∨ to % 8 = 5 := by omega
  rcases this with e | e | e | e | e
  · exact (a.2.2.2 e).trans (b.2.2.2 e).symm
  · exact (a.1 e).trans (b.1 e).symm
  · exact (a.2.2.1 (.inl e)).trans (b.2.2.1 (.inl e)).symm
  · exact (a.2.2.1 (.inr e)).trans (b.2.2.1 (.inr e)).symm
  · exact (a.2.1 e).trans (b.2.1 e).symm
end PyLean.CoreLibs.Frm
