import PyLean.CoreLibs.Osv.Proofs

/-! What the laws mean for a program -/

namespace PyLean.CoreLibs.Osv

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Gal (Made)
open PyLean.CoreLibs.Wkr (opt_none opt_some)

variable {O E S : Type}

/-- The thread keeps one list under 'Py_Repr', and appending to it and deleting from it do what they say (H says that this list has these items). -/
structure Guard (W : World O E S) (H : List O → S → Prop) : Prop where
  found : ∀ l s, H l s → ∃ d g, W.threadDict s = some d ∧ W.dictGet d "Py_Repr" s = (.ok (some g), s) ∧ W.isList g s = true ∧ W.items g s = l ∧ (∀ x, ∃ s', W.append g x s = (.ok (), s') ∧ H (l ++ [x]) s' ∧ W.exc s' = W.exc s) ∧ ∀ i, H (l.eraseIdx i) (W.delAt g i s).2
  excs : ∀ e l s, H l s → H l (W.setExc e s)

structure Deep (F : Fns) : Prop where
  /-- The first Py_ReprEnter(x) is 0, each one until Py_ReprLeave(x) is 1 and changes nothing, and behind that the next one is 0 again. -/
  guard : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) {H}, Guard W H → ∀ l x s, H l s → x ∉ l → ∃ s1 s2, Gives (F.enter W x) s (.ok false, s1) ∧ H (l ++ [x]) s1 ∧ Gives (F.enter W x) s1 (.ok true, s1) ∧ Gives (F.leave W x) s1 (.ok (), s2) ∧ H l s2 ∧ ∃ s3, Gives (F.enter W x) s2 (.ok false, s3)
  /-- repr() of an object that is ASCII is ascii() of it, the same object. -/
  same : ∀ {O E S : Type} (W : World O E S) x r s s', W.reprOf (some x) s = (.ok r, s') → (∀ c ∈ W.chars r s', c < 128) → Gives (F.ascii W (some x)) s (.ok r, s')
  /-- An object of a class with a finalizer that the garbage collector knows: the second call does nothing. -/
  finalized : ∀ {O E S : Type} (W : World O E S) x f s, W.finalize x s = some f → W.isGc x s = true → W.finalized x s = false → (∀ t, W.finalized x (W.setFinalized x t) = true ∧ W.isGc x (W.setFinalized x t) = W.isGc x t) → W.isGc x (f s) = true →
    ∃ s1, s1 = W.setFinalized x (f s) ∧ Gives (F.callFinalizer W x) s (.ok (), s1) ∧ Gives (F.callFinalizer W x) s1 (.ok (), s1)
  /-- `__hash__ = None` makes PyObject_HashNotImplemented() the tp_hash of the class: f raises what this raises, where `As c m e t` says that the object e is an exception of the class c with the text m. So hash(x) is the TypeError "unhashable type: 'C'". -/
  unhashable : ∀ {O E S : Type} (W : World O E S) (As : String → String → E → S → Prop) x f s, W.hashSlot x s = some f → (∀ c m t, Gives (F.hashNot W x) s (.error (.new c m), t) → ∃ e t', f s = (.error e, t') ∧ As c m e t') →
    ∃ e t, Gives (F.hash W x) s (.error (.out e), t) ∧ As "TypeError" ("unhashable type: '" ++ Cll.cut 200 (W.tpName x s) ++ "'") e t
  /-- A class that is ready and has no tp_hash, which no Python code makes -/
  nohash : ∀ {O E S : Type} (W : World O E S) x s, W.hashSlot x s = none → W.isReady x s = true → Gives (F.hash W x) s (.error (.new "TypeError" ("unhashable type: '" ++ Cll.cut 200 (W.tpName x s) ++ "'")), s)
  /-- dir(x) is the list that is made from the answer of `__dir__`, sorted. -/
  dir : ∀ {O E S : Type} (W : World O E S) x f r l s s1 s2 s3 s4, W.special x "__dir__" s = (.ok (some f), s1) → W.callNoArgs f s1 = (.ok r, s2) → W.seqList r s2 = (.ok l, s3) → W.sort l s3 = (.ok (), s4) → Gives (F.dir W (some x)) s (.ok l, s4)
  /-- An object with one reference that is no str is immortal behind the call, and a second call refuses it. The writing of a count and the untracking are what they say. -/
  immortal : ∀ {O E S : Type} (W : World O E S) x s, (∀ n t, W.refcnt x (W.setRefcnt x n t) = n) → (∀ t, W.refcnt x (W.untrack x t) = W.refcnt x t) → W.refcnt x s = 1 → W.isStr x s = false →
    ∃ s1, Gives (F.setImmortal W x) s (.ok true, s1) ∧ Osv.immortal (W.refcnt x s1) = true ∧ Gives (F.setImmortal W x) s1 (.ok false, s1)

theorem ask_ok {α β : Type} {r : Except E α × S} {a : α} {s : S} {y : Res E S β} {K : α → S → Prop} (h : r = (.ok a, s)) (k : K a s) : Ask r y K := by subst h; exact k
theorem deep : Deep fns where
  guard := by
    intro O E S _ W H G l x s h n
    obtain ⟨d, g, h1, h2, h3, h4, h5, _⟩ := G.found l s h
    obtain ⟨s1, a1, a2, a3⟩ := h5 x
    obtain ⟨d', g', k1, k2, k3, k4, _, _⟩ := G.found _ s1 a2
    obtain ⟨d2, g2, m1, m2, m3, m4, _, m6⟩ := G.found _ _ (G.excs none _ s1 a2)
    have e : (l ++ [x]).eraseIdx l.length = l := by simp [List.eraseIdx_append_of_length_le]
    have hl : H l (W.setExc (W.exc s1) (W.delAt g2 l.length (W.setExc none s1)).2) := G.excs _ _ _ (by have := m6 l.length; rw [e] at this; exact this)
    obtain ⟨d3, g3, q1, q2, q3, q4, q5, _⟩ := G.found _ _ hl
    obtain ⟨s3, r1, _⟩ := q5 x
    refine ⟨s1, _, ?_, a2, ?_, ?_, hl, s3, ?_⟩
    · exact (law.enter ..).1 ((opt_some h1).2 (ask_ok h2 ((opt_some rfl).2 ⟨fun m => absurd (h4 ▸ m) n, fun _ => ask_ok a1 rfl⟩)))
    · exact (law.enter ..).1 ((opt_some k1).2 (ask_ok k2 ((opt_some rfl).2 ⟨fun _ => rfl, fun m => absurd (by rw [k4]; simp) m⟩)))
    · refine (law.leave ..).1 fun End hE t ht => ?_
      subst ht
      refine (opt_some m1).2 ?_
      rw [m2]
      refine (opt_some rfl).2 ⟨fun q => ?_, fun _ i hi => ?_⟩
      · rcases q with q | q
        · rw [m3] at q; cases q
        · exact absurd (by rw [m4]; simp) q
      · rw [m4] at hi
        rw [last_one hi ⟨l, [], rfl, by simp, rfl⟩]
        exact (hE _).2 rfl
    · exact (law.enter ..).1 ((opt_some q1).2 (ask_ok q2 ((opt_some rfl).2 ⟨fun m => absurd (q4 ▸ m) n, fun _ => ask_ok r1 rfl⟩)))
  same W x r s s' h a := (law.ascii ..).1 (ask_ok h ⟨fun _ => rfl, fun ⟨c, m, g⟩ => absurd (a c m) (by omega)⟩)
  finalized W x f s h g n k q := by
    refine ⟨_, rfl, (law.callFinalizer ..).1 ((opt_some h).2 ⟨fun a => ?_, fun _ => ⟨fun a => ?_, fun _ => rfl⟩⟩), (law.callFinalizer ..).1 ⟨fun _ => rfl, fun f' _ => ⟨fun a => ?_, fun _ => ⟨fun _ => rfl, fun a => ?_⟩⟩⟩⟩
    · rw [g] at a; cases a
    · rw [n] at a; cases a
    · rw [(k _).2, q] at a; cases a
    · rw [(k _).1] at a; cases a
  unhashable W As x f s h g := by
    obtain ⟨e, t, a, b⟩ := g _ _ _ ((law.hashNot W x s _).1 rfl)
    exact ⟨e, t, (law.hash ..).1 fun No hN => (opt_some h).2 (by rw [a]; exact rfl), b⟩
  nohash W x s h r := (law.hash ..).1 fun No hN => (opt_none h).2 ⟨fun _ => (hN _).2 rfl, fun a => (by rw [r] at a; cases a)⟩
  dir W x f r l s s1 s2 s3 s4 a b c d := ((law.dir W s _).2 x).1 ((law.dirObject ..).1 (ask_ok a ((opt_some rfl).2 (ask_ok b (ask_ok c (ask_ok d rfl))))))
  immortal W x s h1 h2 r n := by
    have key (s1 : _) (e : W.refcnt x s1 = 1) : Osv.immortal (W.refcnt x s1) = false := by rw [e]; decide
    have fin (t : _) : W.refcnt x (W.setRefcnt x 3221225472 t) ≠ 1 := by rw [h1]; decide
    refine ⟨W.setRefcnt x 3221225472 (if W.tracked x s = true then W.untrack x s else s), (law.setImmortal ..).1 ⟨fun q => ?_, fun _ _ s1 a b => ?_⟩, by rw [h1]; decide, (law.setImmortal ..).1 ⟨fun _ => rfl, fun q => absurd q (fin _)⟩⟩
    · rcases q with q | q
      · exact absurd r q
      · rw [n] at q; cases q
    · have e : s1 = if W.tracked x s = true then W.untrack x s else s := by
        cases h : W.tracked x s
        · exact b h
        · exact a h
      have e1 : W.refcnt x s1 = 1 := by rw [e]; split; rw [h2, r]; exact r
      refine ⟨fun q => (by rw [key _ e1] at q; cases q), fun _ => by rw [e]⟩
end PyLean.CoreLibs.Osv
