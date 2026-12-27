import PyLean.TextLibs.Em.AddrLaw
import PyLean.TextLibs.Em.UtilTape

/-! What the parser reads from `name <local@domain>`, exactly: `To F s s' r` says that a step has left the text `r` to read and no comments. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- What is still to be read. -/
def rest (s : Ps) : PStr := s.field.drop s.pos.toNat

structure To (F : Nat) (s s' : Ps) (r : PStr) : Prop where
  ok : Ok F s'
  field : s'.field = s.field
  cl : s'.cl = s.cl
  heap : s'.heap = s.heap
  left : rest s' = r

variable {F : Nat}
theorem To.refl {s : Ps} (h : Ok F s) : To F s s (rest s) := ⟨h, rfl, rfl, rfl, rfl⟩
theorem To.trans {a b c : Ps} {r r' : PStr} (h : To F a b r) (h' : To F b c r') : To F a c r' :=
  ⟨h'.ok, h'.field.trans h.field, h'.cl.trans h.cl, h'.heap.trans h.heap, h'.left⟩

theorem rest_more {s : Ps} (h : Ok F s) : More s ↔ rest s ≠ [] := by
  have := h.low
  unfold More rest; rw [ne_eq, List.drop_eq_nil_iff]; omega
theorem rest_ch {s : Ps} {c : Nat} {t : PStr} (e : rest s = c :: t) : ch s = c := by
  unfold ch; unfold rest at e
  have := congrArg List.head? e
  rw [List.head?_drop] at this
  rw [List.getD_eq_getElem?_getD, this]; rfl
theorem to_adv {s : Ps} (h : Ok F s) {c : Nat} {t : PStr} (e : rest s = c :: t) : To F s { s with pos := s.pos + 1 } t := by
  have l := h.low
  refine ⟨⟨h.small, h.fuel, by show 0 ≤ s.pos + 1; omega⟩, rfl, rfl, rfl, ?_⟩
  show s.field.drop (s.pos + 1).toNat = t
  have : (s.pos + 1).toNat = s.pos.toNat + 1 := by omega
  rw [this, ← List.tail_drop]
  exact congrArg List.tail e

section
variable {α β : Type} {b : String → List V → JM Ps V V}

theorem Runs.pass {pass : β → JM Ps V (β ⊕ α)} {n : Nat} {v : β} {s : Ps} {Q : α → Ps → Prop} (hn : 0 < n)
    (h : Runs (pass v) s fun r s' => match r with | .inl v => Runs (whileX pass (n - 1) v) s' Q | .inr a => Q a s') : Runs (whileX pass n v) s Q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [whileX]
  refine h.bind fun r s' q => ?_
  cases r with
  | inl v => exact q
  | inr a => exact Runs.pure q

theorem Runs.bind' {m : JM Ps V α} {s : Ps} {Q Q' : α → Ps → Prop} (h : Runs m s Q) (h' : ∀ a s', Q a s' → Q' a s') : Runs m s Q' := h.mono h'

theorem e_adv {s : Ps} (h : Ok F s) {c : Nat} {t : PStr} (e : rest s = c :: t) {f : Unit → JM Ps V β} {Q : β → Ps → Prop}
    (k : ∀ s', To F s s' t → Runs (f ()) s' Q) : Runs (adv (adAt b) me >>= f) s Q :=
  Runs.step (p_adv b s) (k _ (to_adv h e))

/-- The end of the field, or a character of `e`. -/
def Stops (e r : PStr) : Prop := ∀ c t, r = c :: t → c ∈ e

/-! ### Atoms -/

theorem e_atom {e : PStr} : ∀ (w : PStr) (s : Ps) (r : PStr) (l : List PStr) (n : Nat), Ok F s → rest s = w ++ r → (∀ c ∈ w, c ∉ e) → Stops e r → w.length < n →
    Runs (whileX (atomPass (adAt b) me (.str e)) n (strs l)) s fun v s' => v = strs (l ++ w.map fun c => [c]) ∧ To F s s' r
  | [], s, r, l, n, h, er, _, st, hn => by
    have er : rest s = r := er
    refine Runs.pass hn ?_
    unfold atomPass
    refine Runs.test (p_lt b s) (fun m => ?_) fun m => Runs.pure ⟨by simp, er ▸ To.refl h⟩
    obtain ⟨c, t, hr⟩ := List.exists_cons_of_ne_nil ((rest_more h).1 m)
    have hc : ch s ∈ e := rest_ch hr ▸ st c t (er ▸ hr)
    refine Runs.test (p_in b s h m _) (fun _ => Runs.pure ⟨by simp, er ▸ To.refl h⟩) fun x => absurd hc x
  | c :: w, s, r, l, n, h, er, hw, st, hn => by
    refine Runs.pass (by omega) ?_
    unfold atomPass
    have m : More s := (rest_more h).2 (by rw [er]; simp)
    have hc : ch s = c := rest_ch er
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_in b s h m _) (fun x => absurd (hc ▸ x) (hw c (by simp))) fun _ => ?_
    refine Runs.step (p_cur b s h m) (e_adv h er fun s1 t1 => Runs.pure ?_)
    have ih := e_atom w s1 r (l ++ [[c]]) (n - 1) t1.ok t1.left (fun x hx => hw x (List.mem_cons_of_mem _ hx)) st (by simp at hn; omega)
    rw [hc]
    show Runs (whileX _ (n - 1) (strs l ++ [V.str [c]])) s1 _
    rw [show strs l ++ [V.str [c]] = strs (l ++ [[c]]) by simp [strs]]
    exact ih.mono fun v s2 ⟨a, t2⟩ => ⟨by rw [a]; simp, t1.trans t2⟩

theorem join_nil : ∀ (l : List PStr), joinT [] l = l.flatten
  | [] => rfl
  | [a] => by simp [joinT]
  | a :: c :: l => by
    show a ++ [] ++ joinT [] (c :: l) = _
    rw [join_nil (c :: l)]; simp
theorem flat_chars (l : PStr) : (l.map fun c => [c]).flatten = l := by
  induction l with
  | nil => rfl
  | cons c l ih => simpa using ih

theorem e_join {s : Ps} (l : List PStr) {Q : V → Ps → Prop} (q : Q (.str l.flatten) s) : Runs (joinE (adAt b) (strs l)) s Q :=
  Runs.of (p_join b s [] l) (join_nil l ▸ q)

/-- `self.getatom(e)`, with `self.atomends` for None. -/
theorem e_getatom {s : Ps} {x : V} {e w r : PStr} (hx : x = .str e ∨ x = .none ∧ e = atomT) (h : Ok F s) (er : rest s = w ++ r) (hw : ∀ c ∈ w, c ∉ e) (st : Stops e r) :
    Runs (getatomP F (adAt b) (me, x)) s fun v s' => v = .str w ∧ To F s s' r := by
  have hn : w.length < F := by
    have := h.fuel
    have : (rest s).length ≤ s.field.length := by unfold rest; rw [List.length_drop]; omega
    rw [er, List.length_append] at this; omega
  have key : Runs (whileX (atomPass (adAt b) me (.str e)) F [V.str []] >>= fun l => joinE (adAt b) l) s fun v s' => v = .str w ∧ To F s s' r :=
    (e_atom w s r [[]] F h er hw st hn).bind fun l s1 ⟨a, t⟩ => by
      rw [a]; exact e_join _ ⟨by simp [flat_chars], t⟩
  rcases hx with rfl | ⟨rfl, rfl⟩
  · exact key
  · exact key

/-! ### White space without comments -/

def blankT : PStr := cs " \t\n\r("

theorem e_goloop : ∀ (k : Nat) (s : Ps) (r : PStr) (l : List PStr) (n : Nat), Ok F s → rest s = List.replicate k 32 ++ r → (∀ c t, r = c :: t → c ∉ blankT) → k < n →
    Runs (whileX (goPass (adAt b) me) n (strs l)) s fun v s' => v = strs (l ++ List.replicate k [32]) ∧ To F s s' r
  | 0, s, r, l, n, h, er, st, hn => by
    have er : rest s = r := by simpa using er
    refine Runs.pass hn ?_
    unfold goPass
    refine Runs.test (p_lt b s) (fun m => ?_) fun m => Runs.pure ⟨by simp, er ▸ To.refl h⟩
    obtain ⟨c, t, hr⟩ := List.exists_cons_of_ne_nil ((rest_more h).1 m)
    have hc := st c t (er ▸ hr)
    have hs := rest_ch hr
    have e : blankT = cs " \t\n\r" ++ [40] := by decide
    rw [e, List.mem_append, List.mem_singleton, not_or] at hc
    refine Runs.step (p_cur b s h m) ?_
    refine Runs.step (m := (adAt b).getattr me "LWS") (a := .str (cs " \t")) (s' := s) rfl ?_
    refine Runs.step (a := .str (cs " \t\n\r")) (s' := s) rfl ?_
    refine Runs.test (P := ch s ∈ cs " \t\n\r") ((p_inB b s _ _).trans (by simp)) (fun w => absurd (hs ▸ w) hc.1) fun _ => ?_
    exact Runs.test (p_is b s h m "(" 40 rfl) (fun w => absurd (hs ▸ w) hc.2) fun _ => Runs.pure ⟨by simp, er ▸ To.refl h⟩
  | k + 1, s, r, l, n, h, er, st, hn => by
    refine Runs.pass (by omega) ?_
    unfold goPass
    have m : More s := (rest_more h).2 (by rw [er]; simp [List.replicate_succ])
    have hs : ch s = 32 := rest_ch (t := List.replicate k 32 ++ r) (by rw [er]; rfl)
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.step (p_cur b s h m) ?_
    refine Runs.step (m := (adAt b).getattr me "LWS") (a := .str (cs " \t")) (s' := s) rfl ?_
    refine Runs.step (a := .str (cs " \t\n\r")) (s' := s) rfl ?_
    refine Runs.test (P := ch s ∈ cs " \t\n\r") ((p_inB b s _ _).trans (by simp)) (fun _ => ?_) fun w => absurd (by rw [hs]; decide) w
    refine Runs.test (p_in b s h m _) (fun w => absurd (hs ▸ w) (by decide)) fun _ => ?_
    refine Runs.step (p_cur b s h m) (e_adv h (c := 32) (t := List.replicate k 32 ++ r) (by rw [er]; rfl) fun s1 t1 => Runs.pure ?_)
    rw [hs]
    show Runs (whileX _ (n - 1) (strs l ++ [V.str [32]])) s1 _
    rw [show strs l ++ [V.str [32]] = strs (l ++ [[32]]) by simp [strs]]
    exact (e_goloop k s1 r (l ++ [[32]]) (n - 1) t1.ok t1.left st (by omega)).mono fun v s2 ⟨a, t2⟩ => ⟨by rw [a]; simp [List.replicate_succ], t1.trans t2⟩

theorem e_gotonext {s : Ps} (k : Nat) {r : PStr} (h : Ok F s) (er : rest s = List.replicate k 32 ++ r) (st : ∀ c t, r = c :: t → c ∉ blankT) :
    Runs (gotonextP F (adAt b) me) s fun v s' => v = .str (List.replicate k 32) ∧ To F s s' r := by
  have hn : k < F := by
    have := h.fuel
    have : (rest s).length ≤ s.field.length := by unfold rest; rw [List.length_drop]; omega
    rw [er, List.length_append, List.length_replicate] at this; omega
  refine (e_goloop k s r [] F h er st hn).bind fun l s1 ⟨a, t⟩ => ?_
  rw [a]; exact e_join _ ⟨by simp [List.flatten_replicate_singleton], t⟩

theorem e_goany : ∀ (w : PStr) (s : Ps) (r : PStr) (l : List PStr) (n : Nat), Ok F s → rest s = w ++ r → (∀ c ∈ w, c ∈ cs " \t\n\r") → (∀ c t, r = c :: t → c ∉ blankT) → w.length < n →
    Runs (whileX (goPass (adAt b) me) n (strs l)) s fun v s' => (∃ l, v = strs l) ∧ To F s s' r
  | [], s, r, l, n, h, er, _, st, hn => (e_goloop 0 s r l n h (by simpa using er) st hn).mono fun v s' ⟨a, t⟩ => ⟨⟨_, a⟩, t⟩
  | c :: w, s, r, l, n, h, er, hw, st, hn => by
    refine Runs.pass (by omega) ?_
    unfold goPass
    have m : More s := (rest_more h).2 (by rw [er]; simp)
    have hs : ch s = c := rest_ch er
    have hc := hw c (by simp)
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.step (p_cur b s h m) ?_
    refine Runs.step (m := (adAt b).getattr me "LWS") (a := .str (cs " \t")) (s' := s) rfl ?_
    refine Runs.step (a := .str (cs " \t\n\r")) (s' := s) rfl ?_
    refine Runs.test (P := ch s ∈ cs " \t\n\r") ((p_inB b s _ _).trans (by simp)) (fun _ => ?_) fun w => absurd (hs ▸ hc) w
    have ih := fun s1 (t1 : To F s s1 (w ++ r)) l => (e_goany w s1 r l (n - 1) t1.ok t1.left (fun x hx => hw x (List.mem_cons_of_mem _ hx)) st (by simp at hn; omega)).mono
      fun v s2 ⟨a, t2⟩ => And.intro a (t1.trans t2)
    refine Runs.test (p_in b s h m _) (fun _ => ?_) fun _ => ?_
    · exact e_adv h er fun s1 t1 => Runs.pure (ih s1 t1 l)
    · refine Runs.step (p_cur b s h m) (e_adv h er fun s1 t1 => Runs.pure ?_)
      show Runs (whileX _ (n - 1) (strs l ++ [V.str [ch s]])) s1 _
      rw [show strs l ++ [V.str [ch s]] = strs (l ++ [[ch s]]) by simp [strs]]
      exact ih s1 t1 _

theorem e_skip {s : Ps} {w r : PStr} (h : Ok F s) (er : rest s = w ++ r) (hw : ∀ c ∈ w, c ∈ cs " \t\n\r") (st : ∀ c t, r = c :: t → c ∉ blankT) :
    Runs (gotonextP F (adAt b) me) s fun _ s' => To F s s' r := by
  have hn : w.length < F := by
    have := h.fuel
    have : (rest s).length ≤ s.field.length := by unfold rest; rw [List.length_drop]; omega
    rw [er, List.length_append] at this; omega
  refine (e_goany w s r [] F h er hw st hn).bind fun l s1 ⟨⟨l', a⟩, t⟩ => ?_
  rw [a]; exact e_join _ t

/-! ### Quoted strings -/

theorem e_delim : ∀ (t : PStr) (s : Ps) (r : PStr) (l : List PStr) (n : Nat), Ok F s → rest s = escT2 t ++ 34 :: r → 13 ∉ t → (escT2 t).length < n →
    Runs (whileX (delimPass (adAt b) me (.str (cs "\"\r")) (.bool false)) n (strs l, false)) s fun v s' => v = strs (l ++ t.map fun c => [c]) ∧ To F s s' r
  | [], s, r, l, n, h, er, _, hn => by
    refine Runs.pass (by omega) ?_
    unfold delimPass
    have er : rest s = 34 :: r := er
    have m : More s := (rest_more h).2 (by rw [er]; simp)
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.test (p_in b s h m _) (fun _ => ?_) fun x => absurd (by rw [rest_ch er]; decide) x
    exact e_adv h er fun s1 t1 => Runs.pure ⟨by simp, t1⟩
  | c :: t, s, r, l, n, h, er, ht, hn => by
    have ht' : 13 ∉ t := fun x => ht (List.mem_cons_of_mem _ x)
    have h13 : c ≠ 13 := fun x => ht (by simp [x])
    refine Runs.pass (by omega) ?_
    unfold delimPass
    by_cases q : c = 92 ∨ c = 34
    · have e2 : escT2 (c :: t) = 92 :: c :: escT2 t := by simp [escT2, q]
      rw [e2] at er hn
      have er : rest s = 92 :: (c :: (escT2 t ++ 34 :: r)) := er
      have m : More s := (rest_more h).2 (by rw [er]; simp)
      have hs := rest_ch er
      refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
      simp only [Bool.false_eq_true, ite_false]
      refine Runs.test (p_in b s h m _) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
      refine Runs.step (a := false) (s' := s) rfl (Runs.step (a := false) (s' := s) rfl ?_)
      simp only [Bool.false_eq_true, ite_false]
      refine Runs.test (p_is b s h m "\\" 92 rfl) (fun _ => ?_) fun x => absurd hs x
      refine e_adv h er fun s1 t1 => Runs.pure ?_
      refine Runs.pass (by simp at hn; omega) ?_
      have m1 : More s1 := (rest_more t1.ok).2 (by rw [t1.left]; simp)
      refine Runs.test (p_lt b s1) (fun _ => ?_) fun x => absurd m1 x
      simp only [ite_true]
      refine Runs.step (p_cur b s1 t1.ok m1) (e_adv t1.ok t1.left fun s2 t2 => Runs.pure ?_)
      rw [rest_ch t1.left]
      show Runs (whileX _ (n - 1 - 1) (strs l ++ [V.str [c]], false)) s2 _
      rw [show strs l ++ [V.str [c]] = strs (l ++ [[c]]) by simp [strs]]
      exact (e_delim t s2 r (l ++ [[c]]) (n - 1 - 1) t2.ok t2.left ht' (by simp at hn; omega)).mono fun v s3 ⟨a, t3⟩ => ⟨by rw [a]; simp, (t1.trans t2).trans t3⟩
    · have e2 : escT2 (c :: t) = c :: escT2 t := by simp [escT2, q]
      rw [e2] at er hn
      have er : rest s = c :: (escT2 t ++ 34 :: r) := er
      have m : More s := (rest_more h).2 (by rw [er]; simp)
      have hs := rest_ch er
      rw [not_or] at q
      refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
      simp only [Bool.false_eq_true, ite_false]
      refine Runs.test (p_in b s h m _) (fun x => absurd (hs ▸ x) (by rw [show cs "\"\r" = [34, 13] by decide]; simp [q.2, h13])) fun _ => ?_
      refine Runs.step (a := false) (s' := s) rfl (Runs.step (a := false) (s' := s) rfl ?_)
      simp only [Bool.false_eq_true, ite_false]
      refine Runs.test (p_is b s h m "\\" 92 rfl) (fun x => absurd (hs ▸ x) q.1) fun _ => ?_
      refine Runs.step (p_cur b s h m) (e_adv h er fun s1 t1 => Runs.pure ?_)
      rw [hs]
      show Runs (whileX _ (n - 1) (strs l ++ [V.str [c]], false)) s1 _
      rw [show strs l ++ [V.str [c]] = strs (l ++ [[c]]) by simp [strs]]
      exact (e_delim t s1 r (l ++ [[c]]) (n - 1) t1.ok t1.left ht' (by simp at hn; omega)).mono fun v s3 ⟨a, t3⟩ => ⟨by rw [a]; simp, t1.trans t3⟩

theorem e_getdelimited {s : Ps} {t r : PStr} (h : Ok F s) (er : rest s = 34 :: (escT2 t ++ 34 :: r)) (ht : 13 ∉ t) :
    Runs (getdelimitedP F (adAt b) (me, .str (cs "\""), .str (cs "\"\r"), .bool false)) s fun v s' => v = .str t ∧ To F s s' r := by
  have hn : (escT2 t).length < F := by
    have := h.fuel
    have : (rest s).length ≤ s.field.length := by unfold rest; rw [List.length_drop]; omega
    rw [er, List.length_cons, List.length_append] at this; omega
  unfold getdelimitedP
  have m : More s := (rest_more h).2 (by rw [er]; simp)
  refine Runs.step (p_cur b s h m) ?_
  refine Runs.test (p_ne b s _ _) (fun x => absurd (by rw [rest_ch er]; decide) x) fun _ => ?_
  refine e_adv h er fun s1 t1 => ?_
  refine (e_delim t s1 r [[]] F t1.ok t1.left ht hn).bind fun l s2 ⟨a, t2⟩ => ?_
  rw [a]; exact e_join _ ⟨by simp [flat_chars], t1.trans t2⟩
end

end PyLean.TextLibs.Em
