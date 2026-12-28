import PyLean.TextLibs.Rt.AddrGram

/-!
The bodies of `AddrlistClass` read what the grammar of AddrGram.lean says. `Val F b k`: every method that `b` stands for does so where `20 * rest + rank ≤ k`;
this is the pattern of `Calls` in Em/AddrLaw.lean, with the values. First part: from `getdelimited` to `getdomain`.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Rt.Adr

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- `s'` has the field of `s`, the text `r` left to read, and the comments `k` behind those of `s`. -/
structure Got (F : Nat) (s s' : Ps) (r : PStr) (k : List PStr) : Prop where
  ok : Ok F s'
  live : s'.cl < s'.heap.length
  field : s'.field = s.field
  cl : s'.cl = s.cl
  com : s'.heap.getD s'.cl [] = s.heap.getD s.cl [] ++ strs k
  left : rest s' = r
/-- After an address: the list of comments may be another one. -/
structure Fin (F : Nat) (s s' : Ps) (r : PStr) : Prop where
  ok : Ok F s'
  live : s'.cl < s'.heap.length
  field : s'.field = s.field
  left : rest s' = r
def pairs (l : List (PStr × PStr)) : List V := l.map fun p => .tup (.chain [.str p.1, .str p.2])
/-- What `getdomain` gives for the domain `d` before `r`: nothing before an `@`. -/
def domainOf (d r : PStr) : PStr := if r.head? = some 64 then [] else d

variable {F : Nat}
theorem Got.refl {s : Ps} (h : Ok F s) (l : s.cl < s.heap.length) : Got F s s (rest s) [] := ⟨h, l, rfl, rfl, by simp [strs], rfl⟩
theorem Got.trans {a b c : Ps} {r r' : PStr} {k k' : List PStr} (h : Got F a b r k) (h' : Got F b c r' k') : Got F a c r' (k ++ k') :=
  ⟨h'.ok, h'.live, h'.field.trans h.field, h'.cl.trans h.cl, by rw [h'.com, h.com]; simp [strs], h'.left⟩
theorem got_of {s s' : Ps} {r : PStr} (t : To F s s' r) (l : s.cl < s.heap.length) : Got F s s' r [] :=
  ⟨t.ok, by rw [t.cl, t.heap]; exact l, t.field, t.cl, by rw [t.cl, t.heap]; simp [strs], t.left⟩
theorem Got.fin {s s' : Ps} {r : PStr} {k : List PStr} (h : Got F s s' r k) : Fin F s s' r := ⟨h.ok, h.live, h.field, h.left⟩
theorem Got.ofTo {a b c : Ps} {r r' : PStr} {k : List PStr} (h : Got F a b r k) (t : To F b c r') : Got F a c r' k := by
  simpa using h.trans (got_of t h.live)

structure Val (F : Nat) (b : String → List V → JM Ps V V) (k : Nat) : Prop where
  delim : ∀ s c e n t v r, Ok F s → rest s = c :: t → Frag e n t v r → 20 * (t.length + 1) + 1 ≤ k →
    Runs (b "getdelimited" [.str [c], .str e, .bool n]) s fun x s' => x = .str v ∧ To F s s' r
  quote_ : ∀ s t v r, Ok F s → rest s = 34 :: t → Quoted t v r → 20 * (t.length + 1) + 2 ≤ k → Runs (b "getquote" []) s fun x s' => x = .str v ∧ To F s s' r
  comment : ∀ s t v r, Ok F s → rest s = 40 :: t → Paren t v r → 20 * (t.length + 1) + 2 ≤ k → Runs (b "getcomment" []) s fun x s' => x = .str v ∧ To F s s' r
  literal : ∀ s t v r, Ok F s → rest s = 91 :: t → Literal t v r → 20 * (t.length + 1) + 2 ≤ k →
    Runs (b "getdomainliteral" []) s fun x s' => x = .str ([91] ++ v ++ [93]) ∧ To F s s' r
  atom0 : ∀ s a r, Ok F s → rest s = a ++ r → (∀ c ∈ a, c ∉ atomT) → Stops atomT r → 20 * (rest s).length + 1 ≤ k → Runs (b "getatom" []) s fun x s' => x = .str a ∧ To F s s' r
  atom1 : ∀ s e a r, Ok F s → rest s = a ++ r → (∀ c ∈ a, c ∉ e) → Stops e r → 20 * (rest s).length + 1 ≤ k → Runs (b "getatom" [.str e]) s fun x s' => x = .str a ∧ To F s s' r
  next : ∀ s w l r, Ok F s → s.cl < s.heap.length → Skip (rest s) w l r → 20 * (rest s).length + 3 ≤ k → Runs (b "gotonext" []) s fun x s' => x = .str w ∧ Got F s s' r l
  phrase : ∀ s w l r, Ok F s → s.cl < s.heap.length → Words (rest s) w l r → 20 * (rest s).length + 3 ≤ k →
    Runs (b "getphraselist" []) s fun x s' => x = .list (.chain (strs w)) ∧ Got F s s' r l
  domain : ∀ s d l r, Ok F s → s.cl < s.heap.length → Domain (rest s) d l r → 20 * (rest s).length + 3 ≤ k →
    Runs (b "getdomain" []) s fun x s' => x = .str (domainOf d r) ∧ Got F s s' r l
  spec : ∀ s a l r, Ok F s → s.cl < s.heap.length → Spec (rest s) a l r → 20 * (rest s).length + 4 ≤ k → Runs (b "getaddrspec" []) s fun x s' => x = .str a ∧ Got F s s' r l
  route : ∀ s t w l u a l2 r, Ok F s → s.cl < s.heap.length → rest s = 60 :: t → Skip t w l u → Route u a l2 r → 20 * (rest s).length + 5 ≤ k →
    Runs (b "getrouteaddr" []) s fun x s' => x = .str a ∧ Got F s s' r (l ++ l2)
  address : ∀ s m r, Ok F s → Addr (rest s) m r → 20 * (rest s).length + 6 ≤ k → Runs (b "getaddress" []) s fun x s' => x = .list (.chain (pairs m)) ∧ Fin F s s' r

theorem strs_add (l : List PStr) (x : PStr) : strs l ++ [V.str x] = strs (l ++ [x]) := by simp [strs]
theorem more_of {s : Ps} {c : Nat} {t : PStr} (h : Ok F s) (e : rest s = c :: t) : More s := (rest_more h).2 (by rw [e]; simp)
theorem notMore {s : Ps} (h : Ok F s) (e : rest s = []) : ¬ More s := fun m => (rest_more h).1 m e
theorem rest_le {s : Ps} (h : Ok F s) {t : PStr} (e : rest s = t) : 2 * t.length + 2 ≤ F := e ▸ rest_fuel h

section
variable {b : String → List V → JM Ps V V} {k : Nat} (H : Val F b k)
include H

/-- `self.commentlist.append(self.getcomment())` -/
theorem v_comment {s : Ps} {t v r : PStr} (h : Ok F s) (l : s.cl < s.heap.length) (e : rest s = 40 :: t) (f : Paren t v r) (hk : 20 * (t.length + 1) + 2 ≤ k) :
    Runs (comment (adAt b) me) s fun _ s' => Got F s s' r [v] := by
  unfold Em.comment
  refine Runs.step (m := (adAt b).getattr me "commentlist") (a := .it s.cl) (s' := s) rfl ?_
  refine Runs.step (a := .bound (.it s.cl) "append") (s' := s) rfl ?_
  refine Runs.bind (H.comment s t v r h e f hk) fun c s1 ⟨ec, t1⟩ => ?_
  subst ec
  refine Runs.step (a := .none) (s' := { s1 with heap := s1.heap.set s.cl (s1.heap.getD s.cl [] ++ [.str v]) }) rfl (Runs.pure ?_)
  refine ⟨⟨t1.ok.small, t1.ok.fuel, t1.ok.low⟩, ?_, t1.field, t1.cl, ?_, t1.left⟩
  · show s1.cl < (s1.heap.set _ _).length
    rw [List.length_set, t1.cl, t1.heap]; exact l
  · show (s1.heap.set s.cl _).getD s1.cl [] = _
    rw [t1.cl, t1.heap]
    simp [List.getD_eq_getElem?_getD, l, strs]

omit H in
theorem v_join {s : Ps} (l : List PStr) {Q : V → Ps → Prop} (q : Q (.str l.flatten) s) : Runs (joinE (adAt b) (strs l)) s Q := e_join l q

omit H in
theorem notOpen {β : Type} {n : Bool} {s : Ps} {f : Bool → JM Ps V β} {Q : β → Ps → Prop} (h : n = true → isCh (adAt b) me "(" s = (.ok false, s)) (q : Runs (f false) s Q) :
    Runs (if n = true then isCh (adAt b) me "(" >>= f else pure false >>= f) s Q := by
  cases n with
  | false => exact Runs.step (a := false) rfl q
  | true => exact Runs.step (h rfl) q

theorem v_delim {e : PStr} {n : Bool} {t v r : PStr} (f : Frag e n t v r) : ∀ (s : Ps) (l : List PStr) (N : Nat), Ok F s → rest s = t → t.length < N → 20 * t.length + 2 ≤ k →
    Runs (whileX (delimPass (adAt b) me (.str e) (.bool n)) N (strs l, false)) s fun x s' => (∃ l', x = strs l' ∧ l'.flatten = l.flatten ++ v) ∧ To F s s' r := by
  induction f with
  | over =>
    intro s l N h er hN _
    refine Runs.pass (by omega) ?_
    unfold delimPass
    exact Runs.test (p_lt b s) (fun m => absurd m (notMore h er)) fun _ => Runs.pure ⟨⟨l, rfl, by simp⟩, er ▸ To.refl h⟩
  | @close e n c t hc =>
    intro s l N h er hN _
    refine Runs.pass (by omega) ?_
    unfold delimPass
    have m := more_of h er
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.test (p_in b s h m _) (fun _ => ?_) fun x => absurd (rest_ch er ▸ hc) x
    exact e_adv h er fun s1 t1 => Runs.pure ⟨⟨l, rfl, by simp⟩, t1⟩
  | @lone e n h92 =>
    intro s l N h er hN _
    have m := more_of h er
    have hs := rest_ch er
    refine Runs.pass (by omega) ?_
    unfold delimPass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.test (p_in b s h m _) (fun x => absurd (hs ▸ x) h92) fun _ => ?_
    refine Runs.step (a := n) (s' := s) rfl ?_
    refine notOpen (fun _ => (p_is b s h m "(" 40 rfl).trans (by rw [hs]; rfl)) ?_
    refine Runs.test (p_is b s h m "\\" 92 rfl) (fun _ => ?_) fun x => absurd hs x
    refine e_adv h er fun s1 t1 => Runs.pure ?_
    refine Runs.pass (by simp at hN; omega) ?_
    exact Runs.test (p_lt b s1) (fun m => absurd m (notMore t1.ok t1.left)) fun _ => Runs.pure ⟨⟨l, rfl, by simp⟩, t1⟩
  | @pair e n c t v r h92 f ih =>
    intro s l N h er hN hk
    have m := more_of h er
    have hs := rest_ch er
    refine Runs.pass (by omega) ?_
    unfold delimPass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.test (p_in b s h m _) (fun x => absurd (hs ▸ x) h92) fun _ => ?_
    refine Runs.step (a := n) (s' := s) rfl ?_
    refine notOpen (fun _ => (p_is b s h m "(" 40 rfl).trans (by rw [hs]; rfl)) ?_
    refine Runs.test (p_is b s h m "\\" 92 rfl) (fun _ => ?_) fun x => absurd hs x
    refine e_adv h er fun s1 t1 => Runs.pure ?_
    simp only [List.length_cons] at hN hk
    refine Runs.pass (by omega) ?_
    have m1 := more_of t1.ok t1.left
    refine Runs.test (p_lt b s1) (fun _ => ?_) fun x => absurd m1 x
    simp only [ite_true]
    refine Runs.step (p_cur b s1 t1.ok m1) (e_adv t1.ok t1.left fun s2 t2 => Runs.pure ?_)
    rw [rest_ch t1.left]
    show Runs (whileX _ (N - 1 - 1) (strs l ++ [V.str [c]], false)) s2 _
    rw [strs_add]
    exact (ih s2 _ (N - 1 - 1) t2.ok t2.left (by omega) (by omega)).mono fun x s3 ⟨⟨l', a, e2⟩, t3⟩ => ⟨⟨l', a, by rw [e2]; simp⟩, (t1.trans t2).trans t3⟩
  | @inner e t w u v r h40 f1 f2 _ ih =>
    intro s l N h er hN hk
    have m := more_of h er
    have hs := rest_ch er
    have hl := f1.len
    simp only [List.length_cons] at hN hk
    refine Runs.pass (by omega) ?_
    unfold delimPass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.test (p_in b s h m _) (fun x => absurd (hs ▸ x) h40) fun _ => ?_
    refine Runs.step (a := true) (s' := s) rfl ?_
    simp only [ite_true]
    refine Runs.test (P := ch s = 40) (p_is b s h m "(" 40 rfl) (fun _ => ?_) fun x => absurd hs x
    refine Runs.bind (H.comment s t w u h er f1 (by omega)) fun x s1 ⟨ex, t1⟩ => Runs.pure ?_
    subst ex
    show Runs (whileX _ (N - 1) (strs l ++ [V.str w], false)) s1 _
    rw [strs_add]
    exact (ih s1 _ (N - 1) t1.ok t1.left (by omega) (by omega)).mono fun x s3 ⟨⟨l', a, e2⟩, t3⟩ => ⟨⟨l', a, by rw [e2]; simp⟩, t1.trans t3⟩
  | @char e n c t v r he h92 h40 f ih =>
    intro s l N h er hN hk
    have m := more_of h er
    have hs := rest_ch er
    simp only [List.length_cons] at hN hk
    refine Runs.pass (by omega) ?_
    unfold delimPass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.test (p_in b s h m _) (fun x => absurd (hs ▸ x) he) fun _ => ?_
    refine Runs.step (a := n) (s' := s) rfl ?_
    refine notOpen (fun a => (p_is b s h m "(" 40 rfl).trans (by rw [hs]; simp [h40 a])) ?_
    refine Runs.test (p_is b s h m "\\" 92 rfl) (fun x => absurd (hs ▸ x) h92) fun _ => ?_
    refine Runs.step (p_cur b s h m) (e_adv h er fun s1 t1 => Runs.pure ?_)
    rw [hs]
    show Runs (whileX _ (N - 1) (strs l ++ [V.str [c]], false)) s1 _
    rw [strs_add]
    exact (ih s1 _ (N - 1) t1.ok t1.left (by omega) (by omega)).mono fun x s3 ⟨⟨l', a, e2⟩, t3⟩ => ⟨⟨l', a, by rw [e2]; simp⟩, t1.trans t3⟩

theorem v_getdelimited {s : Ps} {c : Nat} {e : PStr} {n : Bool} {t v r : PStr} (h : Ok F s) (er : rest s = c :: t) (f : Frag e n t v r) (hk : 20 * (t.length + 1) + 1 ≤ k + 1) :
    Runs (getdelimitedP F (adAt b) (me, .str [c], .str e, .bool n)) s fun x s' => x = .str v ∧ To F s s' r := by
  have hF := rest_le h er
  simp only [List.length_cons] at hF
  unfold getdelimitedP
  refine Runs.step (p_cur b s h (more_of h er)) ?_
  refine Runs.test (p_ne b s _ _) (fun x => absurd (by rw [rest_ch er]) x) fun _ => ?_
  refine e_adv h er fun s1 t1 => ?_
  refine (v_delim H f s1 [[]] F t1.ok t1.left (by omega) (by omega)).bind fun l s2 ⟨⟨l', a, e2⟩, t2⟩ => ?_
  subst a
  exact v_join l' ⟨by rw [e2]; rfl, t1.trans t2⟩

/-! ### White space and comments -/

theorem v_go {t w r : PStr} {c : List PStr} (d : Skip t w c r) : ∀ (s : Ps) (l : List PStr) (N : Nat), Ok F s → s.cl < s.heap.length → rest s = t → t.length < N → 20 * t.length + 2 ≤ k →
    Runs (whileX (goPass (adAt b) me) N (strs l)) s fun x s' => (∃ l', x = strs l' ∧ l'.flatten = l.flatten ++ w) ∧ Got F s s' r c := by
  have bl : blankT = cs " \t\n\r" ++ [40] := by decide
  have enter {s : Ps} {l : List PStr} {c : Nat} {t : PStr} (h : Ok F s) (er : rest s = c :: t) {Q : List V ⊕ List V → Ps → Prop}
      (white : c ∈ cs " \t\n\r" → Runs (do
        if ← curIn (adAt b) me ((adAt b).str (cs "\n\r")) then adv (adAt b) me; return .inl (strs l)
        else let x ← cur (adAt b) me; adv (adAt b) me; return .inl (strs l ++ [x])) s Q)
      (other : c ∉ cs " \t\n\r" → Runs (do if ← isCh (adAt b) me "(" then comment (adAt b) me; return .inl (strs l) else return .inr (strs l)) s Q) :
      Runs (goPass (adAt b) me (strs l)) s Q := by
    have m := more_of h er
    unfold goPass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.step (p_cur b s h m) ?_
    refine Runs.step (m := (adAt b).getattr me "LWS") (a := .str (cs " \t")) (s' := s) rfl ?_
    refine Runs.step (a := .str (cs " \t\n\r")) (s' := s) rfl ?_
    exact Runs.test (P := ch s ∈ cs " \t\n\r") ((p_inB b s _ _).trans (by simp)) (fun x => white (rest_ch er ▸ x)) fun x => other (rest_ch er ▸ x)
  induction d with
  | @done r st =>
    intro s l N h lv er hN _
    refine Runs.pass (by omega) ?_
    have fin : Got F s s r [] := er ▸ Got.refl h lv
    cases r with
    | nil =>
      unfold goPass
      exact Runs.test (p_lt b s) (fun m => absurd m (notMore h er)) fun _ => Runs.pure ⟨⟨l, rfl, by simp⟩, fin⟩
    | cons c u =>
      have hc := st c u rfl
      rw [bl, List.mem_append, List.mem_singleton, not_or] at hc
      refine enter h er (fun x => absurd x hc.1) fun _ => ?_
      exact Runs.test (p_is b s h (more_of h er) "(" 40 rfl) (fun x => absurd (rest_ch er ▸ x) hc.2) fun _ => Runs.pure ⟨⟨l, rfl, by simp⟩, fin⟩
  | @blank c t w q r hc d ih =>
    intro s l N h lv er hN hk
    simp only [List.length_cons] at hN hk
    have m := more_of h er
    refine Runs.pass (by omega) (enter h er (fun _ => ?_) fun x => absurd ((by decide : ∀ y ∈ cs " \t", y ∈ cs " \t\n\r") _ hc) x)
    refine Runs.test (p_in b s h m _) (fun x => absurd (rest_ch er ▸ x) ((by decide : ∀ y ∈ cs " \t", y ∉ cs "\n\r") _ hc)) fun _ => ?_
    refine Runs.step (p_cur b s h m) (e_adv h er fun s1 t1 => Runs.pure ?_)
    rw [rest_ch er]
    show Runs (whileX _ (N - 1) (strs l ++ [V.str [c]])) s1 _
    rw [strs_add]
    have g := got_of t1 lv
    exact (ih s1 _ (N - 1) t1.ok g.live t1.left (by omega) (by omega)).mono fun x s2 ⟨⟨l', a, e2⟩, g2⟩ => ⟨⟨l', a, by rw [e2]; simp⟩, g.trans g2⟩
  | @line c t w q r hc d ih =>
    intro s l N h lv er hN hk
    simp only [List.length_cons] at hN hk
    have m := more_of h er
    refine Runs.pass (by omega) (enter h er (fun _ => ?_) fun x => absurd ((by decide : ∀ y ∈ cs "\n\r", y ∈ cs " \t\n\r") _ hc) x)
    refine Runs.test (p_in b s h m _) (fun _ => ?_) fun x => absurd (rest_ch er ▸ hc) x
    refine e_adv h er fun s1 t1 => Runs.pure ?_
    have g := got_of t1 lv
    exact (ih s1 l (N - 1) t1.ok g.live t1.left (by omega) (by omega)).mono fun x s2 ⟨a, g2⟩ => ⟨a, g.trans g2⟩
  | @comment t v u w q r f d ih =>
    intro s l N h lv er hN hk
    simp only [List.length_cons] at hN hk
    have m := more_of h er
    have hl := f.len
    refine Runs.pass (by omega) (enter h er (fun x => absurd x (by decide)) fun _ => ?_)
    refine Runs.test (p_is b s h m "(" 40 rfl) (fun _ => ?_) fun x => absurd (rest_ch er) x
    refine Runs.bind (v_comment H h lv er f (by omega)) fun _ s1 g => Runs.pure ?_
    exact (ih s1 l (N - 1) g.ok g.live g.left (by omega) (by omega)).mono fun x s2 ⟨a, g2⟩ => ⟨a, g.trans g2⟩

theorem v_gotonext {s : Ps} {w r : PStr} {c : List PStr} (h : Ok F s) (lv : s.cl < s.heap.length) (d : Skip (rest s) w c r) (hk : 20 * (rest s).length + 3 ≤ k + 1) :
    Runs (gotonextP F (adAt b) me) s fun x s' => x = .str w ∧ Got F s s' r c := by
  have hF := rest_fuel h
  unfold gotonextP
  refine (v_go H d s [] F h lv rfl (by omega) (by omega)).bind fun l s1 ⟨⟨l', a, e⟩, g⟩ => ?_
  subst a
  exact v_join l' ⟨by rw [e]; rfl, g⟩

/-! ### Phrases -/

theorem v_words {t r : PStr} {w c : List PStr} (d : Words t w c r) : ∀ (s : Ps) (l : List PStr) (N : Nat), Ok F s → s.cl < s.heap.length → rest s = t → t.length < N → 20 * t.length + 2 ≤ k →
    Runs (whileX (phrasePass (adAt b) me) N (strs l)) s fun x s' => x = strs (l ++ w) ∧ Got F s s' r c := by
  have pin : ∀ x ∈ stopT, x ∈ phraseT ∧ x ∉ cs " \t\r\n" ∧ x ≠ 34 ∧ x ≠ 40 := by decide
  induction d with
  | @done r st =>
    intro s l N h lv er hN _
    refine Runs.pass (by omega) ?_
    unfold phrasePass
    have fin : Got F s s r [] := er ▸ Got.refl h lv
    refine Runs.test (p_lt b s) (fun m => ?_) fun _ => Runs.pure ⟨by simp, fin⟩
    obtain ⟨c, u, hr⟩ := List.exists_cons_of_ne_nil ((rest_more h).1 m)
    have hs := rest_ch hr
    obtain ⟨p1, p2, p3, p4⟩ := pin c (st c u (er ▸ hr))
    refine Runs.test (p_attr b s h m "FWS" (cs " \t\r\n") rfl) (fun x => absurd (hs ▸ x) p2) fun _ => ?_
    refine Runs.test (p_is b s h m "\"" 34 rfl) (fun x => absurd (hs ▸ x) p3) fun _ => ?_
    refine Runs.test (p_is b s h m "(" 40 rfl) (fun x => absurd (hs ▸ x) p4) fun _ => ?_
    exact Runs.test (p_attr b s h m "phraseends" phraseT rfl) (fun _ => Runs.pure ⟨by simp, fin⟩) fun x => absurd (hs ▸ p1) x
  | @blank c t w q r hc d ih =>
    intro s l N h lv er hN hk
    simp only [List.length_cons] at hN hk
    have m := more_of h er
    refine Runs.pass (by omega) ?_
    unfold phrasePass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_attr b s h m "FWS" (cs " \t\r\n") rfl) (fun _ => ?_) fun x => absurd (rest_ch er ▸ hc) x
    refine e_adv h er fun s1 t1 => Runs.pure ?_
    have g := got_of t1 lv
    exact (ih s1 l (N - 1) t1.ok g.live t1.left (by omega) (by omega)).mono fun x s2 ⟨a, g2⟩ => ⟨a, g.trans g2⟩
  | @quoted t v u w q r f d ih =>
    intro s l N h lv er hN hk
    simp only [List.length_cons] at hN hk
    have m := more_of h er
    have hs := rest_ch er
    have hl := f.len
    refine Runs.pass (by omega) ?_
    unfold phrasePass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_attr b s h m "FWS" (cs " \t\r\n") rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is b s h m "\"" 34 rfl) (fun _ => ?_) fun x => absurd hs x
    refine Runs.bind (H.quote_ s t v u h er f (by omega)) fun x s1 ⟨ex, t1⟩ => Runs.pure ?_
    subst ex
    show Runs (whileX _ (N - 1) (strs l ++ [V.str v])) s1 _
    rw [strs_add]
    have g := got_of t1 lv
    exact (ih s1 _ (N - 1) t1.ok g.live t1.left (by omega) (by omega)).mono fun x s2 ⟨a, g2⟩ => ⟨by rw [a]; simp, g.trans g2⟩
  | @comment t v u w q r f d ih =>
    intro s l N h lv er hN hk
    simp only [List.length_cons] at hN hk
    have m := more_of h er
    have hs := rest_ch er
    have hl := f.len
    refine Runs.pass (by omega) ?_
    unfold phrasePass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_attr b s h m "FWS" (cs " \t\r\n") rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is b s h m "\"" 34 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is b s h m "(" 40 rfl) (fun _ => ?_) fun x => absurd hs x
    refine Runs.bind (v_comment H h lv er f (by omega)) fun _ s1 g => Runs.pure ?_
    exact (ih s1 l (N - 1) g.ok g.live g.left (by omega) (by omega)).mono fun x s2 ⟨a, g2⟩ => ⟨a, g.trans g2⟩
  | @word t a u w q r f d ih =>
    intro s l N h lv er hN hk
    have hl := f.len
    obtain ⟨c, a', ea⟩ := List.exists_cons_of_ne_nil f.ne
    have er2 : rest s = c :: (a' ++ u) := by rw [er, f.is, ea]; rfl
    have m := more_of h er2
    have hs := rest_ch er2
    have hc : c ∉ phraseT := f.free c (by rw [ea]; simp)
    have no : ∀ {x : Nat}, x ∈ phraseT → ch s ≠ x := fun hx e => hc (hs ▸ e ▸ hx)
    refine Runs.pass (by omega) ?_
    unfold phrasePass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_attr b s h m "FWS" (cs " \t\r\n") rfl) (fun x => absurd rfl (no (fws_phrase _ x))) fun _ => ?_
    refine Runs.test (p_is b s h m "\"" 34 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
    refine Runs.test (p_is b s h m "(" 40 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
    refine Runs.test (p_attr b s h m "phraseends" phraseT rfl) (fun x => absurd (hs ▸ x) hc) fun _ => ?_
    refine Runs.step (m := (adAt b).getattr me "getatom") (a := .bound me "getatom") (s' := s) rfl ?_
    refine Runs.step (m := (adAt b).getattr me "phraseends") (a := .str phraseT) (s' := s) rfl ?_
    refine Runs.bind (H.atom1 s phraseT a u h (er.trans f.is) f.free f.stop (by rw [er]; omega)) fun x s1 ⟨ex, t1⟩ => Runs.pure ?_
    subst ex
    show Runs (whileX _ (N - 1) (strs l ++ [V.str a])) s1 _
    rw [strs_add]
    have g := got_of t1 lv
    exact (ih s1 _ (N - 1) t1.ok g.live t1.left (by omega) (by omega)).mono fun x s2 ⟨a, g2⟩ => ⟨by rw [a]; simp, g.trans g2⟩

theorem v_getphraselist {s : Ps} {r : PStr} {w c : List PStr} (h : Ok F s) (lv : s.cl < s.heap.length) (d : Words (rest s) w c r) (hk : 20 * (rest s).length + 3 ≤ k + 1) :
    Runs (getphraselistP F (adAt b) me) s fun x s' => x = .list (.chain (strs w)) ∧ Got F s s' r c := by
  have hF := rest_fuel h
  unfold getphraselistP
  exact (v_words H d s [] F h lv rfl (by omega) (by omega)).bind fun l s1 ⟨a, g⟩ => Runs.pure ⟨by rw [a]; rfl, g⟩

/-! ### Domains -/

theorem v_dom {t d r : PStr} {c : List PStr} (D : Domain t d c r) : ∀ (s : Ps) (l : List PStr) (N : Nat), Ok F s → s.cl < s.heap.length → rest s = t → t.length < N → 20 * t.length + 2 ≤ k →
    Runs (whileX (domainPass (adAt b) me) N (strs l)) s fun x s' =>
      (if r.head? = some 64 then x = none else ∃ l', x = some (strs l') ∧ l'.flatten = l.flatten ++ d) ∧ Got F s s' r c := by
  have pin : ∀ x ∈ cs ")<>@,:;\"]\r\n", x ∈ atomT ∧ x ∉ lwsT ∧ x ≠ 40 ∧ x ≠ 91 ∧ x ≠ 46 := by decide
  have app {r : PStr} {x : Option (List V)} {l : List PStr} {w d : PStr} (h : if r.head? = some 64 then x = none else ∃ l', x = some (strs l') ∧ l'.flatten = (l ++ [w]).flatten ++ d) :
      if r.head? = some 64 then x = none else ∃ l', x = some (strs l') ∧ l'.flatten = l.flatten ++ (w ++ d) := by
    split
    · rwa [if_pos (by assumption)] at h
    · rw [if_neg (by assumption)] at h; obtain ⟨l', a, e⟩ := h; exact ⟨l', a, by rw [e]; simp⟩
  induction D with
  | @done r st =>
    intro s l N h lv er hN _
    refine Runs.pass (by omega) ?_
    unfold domainPass
    have fin : Got F s s r [] := er ▸ Got.refl h lv
    refine Runs.test (p_lt b s) (fun m => ?_) fun m => Runs.pure ⟨?_, fin⟩
    · obtain ⟨c, u, hr⟩ := List.exists_cons_of_ne_nil ((rest_more h).1 m)
      have hs := rest_ch hr
      have hr' : r = c :: u := er ▸ hr
      obtain ⟨p1, p2, p3, p4, p5⟩ := pin c (st c u hr')
      refine Runs.test (p_attr b s h m "LWS" lwsT rfl) (fun x => absurd (hs ▸ x) p2) fun _ => ?_
      refine Runs.test (p_is b s h m "(" 40 rfl) (fun x => absurd (hs ▸ x) p3) fun _ => ?_
      refine Runs.test (p_is b s h m "[" 91 rfl) (fun x => absurd (hs ▸ x) p4) fun _ => ?_
      refine Runs.test (p_is b s h m "." 46 rfl) (fun x => absurd (hs ▸ x) p5) fun _ => ?_
      refine Runs.test (p_is b s h m "@" 64 rfl) (fun x => Runs.pure ⟨?_, fin⟩) fun x => ?_
      · rw [if_pos (by rw [hr', ← hs, x]; rfl)]
      · refine Runs.test (p_attr b s h m "atomends" atomT rfl) (fun _ => Runs.pure ⟨?_, fin⟩) fun x => absurd (hs ▸ p1) x
        rw [if_neg (by rw [hr', ← hs]; simpa using x)]; exact ⟨l, rfl, by simp⟩
    · have : r = [] := by
        rcases r with _ | ⟨c, u⟩
        · rfl
        · exact absurd (more_of h er) m
      subst this
      rw [if_neg (by simp)]; exact ⟨l, rfl, by simp⟩
  | @blank c t d q r hc D ih =>
    intro s l N h lv er hN hk
    simp only [List.length_cons] at hN hk
    have m := more_of h er
    refine Runs.pass (by omega) ?_
    unfold domainPass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_attr b s h m "LWS" lwsT rfl) (fun _ => ?_) fun x => absurd (rest_ch er ▸ hc) x
    refine e_adv h er fun s1 t1 => Runs.pure ?_
    have g := got_of t1 lv
    exact (ih s1 l (N - 1) t1.ok g.live t1.left (by omega) (by omega)).mono fun x s2 ⟨a, g2⟩ => ⟨a, g.trans g2⟩
  | @comment t v u d q r f D ih =>
    intro s l N h lv er hN hk
    simp only [List.length_cons] at hN hk
    have m := more_of h er
    have hs := rest_ch er
    have hl := f.len
    refine Runs.pass (by omega) ?_
    unfold domainPass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_attr b s h m "LWS" lwsT rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is b s h m "(" 40 rfl) (fun _ => ?_) fun x => absurd hs x
    refine Runs.bind (v_comment H h lv er f (by omega)) fun _ s1 g => Runs.pure ?_
    exact (ih s1 l (N - 1) g.ok g.live g.left (by omega) (by omega)).mono fun x s2 ⟨a, g2⟩ => ⟨a, g.trans g2⟩
  | @literal t v u d q r f D ih =>
    intro s l N h lv er hN hk
    simp only [List.length_cons] at hN hk
    have m := more_of h er
    have hs := rest_ch er
    have hl := f.len
    refine Runs.pass (by omega) ?_
    unfold domainPass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_attr b s h m "LWS" lwsT rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is b s h m "(" 40 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is b s h m "[" 91 rfl) (fun _ => ?_) fun x => absurd hs x
    refine Runs.bind (H.literal s t v u h er f (by omega)) fun x s1 ⟨ex, t1⟩ => Runs.pure ?_
    subst ex
    show Runs (whileX _ (N - 1) (strs l ++ [V.str _])) s1 _
    rw [strs_add]
    have g := got_of t1 lv
    exact (ih s1 _ (N - 1) t1.ok g.live t1.left (by omega) (by omega)).mono fun x s2 ⟨a, g2⟩ => ⟨app a, g.trans g2⟩
  | @dot t d q r D ih =>
    intro s l N h lv er hN hk
    simp only [List.length_cons] at hN hk
    have m := more_of h er
    have hs := rest_ch er
    refine Runs.pass (by omega) ?_
    unfold domainPass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_attr b s h m "LWS" lwsT rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is b s h m "(" 40 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is b s h m "[" 91 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is b s h m "." 46 rfl) (fun _ => ?_) fun x => absurd hs x
    refine e_adv h er fun s1 t1 => Runs.pure ?_
    show Runs (whileX _ (N - 1) (strs l ++ [V.str [46]])) s1 _
    rw [strs_add]
    have g := got_of t1 lv
    exact (ih s1 _ (N - 1) t1.ok g.live t1.left (by omega) (by omega)).mono fun x s2 ⟨a, g2⟩ => ⟨app a, g.trans g2⟩
  | @word t a u d q r f D ih =>
    intro s l N h lv er hN hk
    have hl := f.len
    obtain ⟨c, a', ea⟩ := List.exists_cons_of_ne_nil f.ne
    have er2 : rest s = c :: (a' ++ u) := by rw [er, f.is, ea]; rfl
    have m := more_of h er2
    have hs := rest_ch er2
    have hc : c ∉ atomT := f.free c (by rw [ea]; simp)
    have no : ∀ {x : Nat}, x ∈ atomT → ch s ≠ x := fun hx e => hc (hs ▸ e ▸ hx)
    refine Runs.pass (by omega) ?_
    unfold domainPass
    refine Runs.test (p_lt b s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_attr b s h m "LWS" lwsT rfl) (fun x => absurd rfl (no (lws_atom _ x))) fun _ => ?_
    refine Runs.test (p_is b s h m "(" 40 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
    refine Runs.test (p_is b s h m "[" 91 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
    refine Runs.test (p_is b s h m "." 46 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
    refine Runs.test (p_is b s h m "@" 64 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
    refine Runs.test (p_attr b s h m "atomends" atomT rfl) (fun x => absurd (hs ▸ x) hc) fun _ => ?_
    refine Runs.bind (H.atom0 s a u h (er.trans f.is) f.free f.stop (by rw [er]; omega)) fun x s1 ⟨ex, t1⟩ => Runs.pure ?_
    subst ex
    show Runs (whileX _ (N - 1) (strs l ++ [V.str a])) s1 _
    rw [strs_add]
    have g := got_of t1 lv
    exact (ih s1 _ (N - 1) t1.ok g.live t1.left (by omega) (by omega)).mono fun x s2 ⟨a, g2⟩ => ⟨app a, g.trans g2⟩

theorem v_getdomain {s : Ps} {d r : PStr} {c : List PStr} (h : Ok F s) (lv : s.cl < s.heap.length) (D : Domain (rest s) d c r) (hk : 20 * (rest s).length + 3 ≤ k + 1) :
    Runs (getdomainP F (adAt b) me) s fun x s' => x = .str (domainOf d r) ∧ Got F s s' r c := by
  have hF := rest_fuel h
  unfold getdomainP domainOf
  refine (v_dom H D s [] F h lv rfl (by omega) (by omega)).bind fun l s1 ⟨a, g⟩ => ?_
  split at a
  · subst a; exact Runs.pure ⟨by rw [if_pos (by assumption)]; rfl, g⟩
  · obtain ⟨l', a, e⟩ := a; subst a
    exact v_join l' ⟨by rw [if_neg (by assumption), e]; rfl, g⟩
end
end PyLean.TextLibs.Rt.Adr
