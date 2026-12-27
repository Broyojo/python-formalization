import PyLean.TextLibs.Em.PairAddr
import PyLean.TextLibs.Em.QuoEval

/-! `parseaddr(formataddr((name, addr)))`, for every name in ASCII and every address `local@domain` of two dot-atoms. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### The statement -/

/-- The words of a text: what stands between the characters blank, tab, CR and LF. -/
def wordsA : PStr → List PStr
  | [] => []
  | c :: t => if c ∈ cs " \t\r\n" then wordsA t else match t with
    | [] => [[c]]
    | d :: _ => if d ∈ cs " \t\r\n" then [c] :: wordsA t else match wordsA t with
      | [] => [[c]]
      | l :: r => (c :: l) :: r

/-- An atom of ASCII characters, RFC 5322, section 3.2.3, and more: no blank, no control character that is white space, none of `()<>@,:;.\"[]`. -/
def AtomA (a : PStr) : Prop := a ≠ [] ∧ ∀ c ∈ a, c < 128 ∧ c ∉ cs "()<>@,:;.\\\"[]" ∧ UnicodeObj.isSpace c = false

/-- One of the characters for which `formataddr` puts quotes about a name. -/
def Special (name : PStr) : Prop := ∃ c ∈ name, c ∈ cs "][\\()<>@,:;\"."
instance (name : PStr) : Decidable (Special name) := inferInstanceAs (Decidable (∃ c ∈ name, _))

/-- For every name in ASCII, without a CR if it has a special character, and every address `local@domain` of two dot-atoms, `formataddr((name, addr))` gives a
text, and `parseaddr` of this text, strict or not, gives `(name, addr)` back if the name has a special character, and else `(' '.join(words), addr)` with the
words of the name. -/
def PairLaw : Prop := ∀ (F n : Nat) (name : PStr) (as ds : List PStr) (strict : Bool) (s s' : St),
  (∀ c ∈ name, c < 128) → (Special name → 13 ∉ name) → as ≠ [] → (∀ a ∈ as, AtomA a) → ds ≠ [] → (∀ a ∈ ds, AtomA a) →
  let addr := joinT (cs ".") as ++ cs "@" ++ joinT (cs ".") ds
  2 * (name.length + addr.length) + 10 ≤ F → 2 * ((name.length + addr.length : Nat) : Int) + 10 ≤ ssizeMax →
  ∃ t s1 s2, formataddrP (utQ F (n + 5)) (.tup (.chain [.str name, .str addr]), .str (cs "utf-8")) s = (.ok (.str t), s1) ∧
    parseaddrP (utQ F (n + 5)) (.str t, .bool strict) s' = (.ok (.tup (.chain [.str (if Special name then name else joinT (cs " ") (wordsA name)), .str addr])), s2)

/-! ### The generator of characters -/

/-- What `_iter_escaped_chars` yields from the position `i` on. -/
def escL : Nat → Bool → PStr → List (Nat × PStr)
  | i, true, [] => [(i - 1, [92])]
  | _, false, [] => []
  | i, true, c :: t => (i, [92, c]) :: escL (i + 1) false t
  | i, false, c :: t => if c = 92 then escL (i + 1) true t else (i, [c]) :: escL (i + 1) false t
def pr (p : Nat × PStr) : V := .tup (.chain [.int p.1, .str p.2])

theorem next_cons {s : St} {k : Nat} {a : V} {l : List V} (h : s.its.getD k [] = a :: l) : tapeNext (.it k) s = (.ok (some a), { s with its := s.its.set k l }) := by
  show (match s.its.getD k [] with | [] => (.ok none, s) | a :: l => (.ok (some a), { s with its := s.its.set k l }) : Out St V (Option V)) = _
  rw [h]
theorem next_nil {s : St} {k : Nat} (h : s.its.getD k [] = []) : tapeNext (.it k) s = (.ok none, s) := by
  show (match s.its.getD k [] with | [] => (.ok none, s) | a :: l => (.ok (some a), { s with its := s.its.set k l }) : Out St V (Option V)) = _
  rw [h]
theorem its_set {s : St} {k : Nat} {l : List V} (h : k < s.its.length) : (s.its.set k l).getD k [] = l := by simp [h]

theorem u_eq (F n : Nat) (s : St) (x y : PStr) : eqX (utQ F (n + 1)) (.str x) (.str y) s = (.ok (decide (x = y)), s) := by
  show ((.ok (decide (V.str x = V.str y)), s) : Out St V Bool) = _
  simp [V.str.injEq]

/-- The world in which `yields` runs the generator. -/
def yW (W : XWorld St V) : XWorld St V := { W with prim := fun n l => match n, l with
      | "yield", [p] => fun s => (.ok .none, { s with log := p :: s.log })
      | _, _ => W.prim n l }

theorem esc_loop (F n k : Nat) : ∀ (t : PStr) (i : Nat) (e : Bool) (m : Nat) (v : V) (s : St), k < s.its.length →
    s.its.getD k [] = (t.zipIdx i).map (fun p => .tup (.chain [.int p.2, .str [p.1]])) → t.length < m → (e = true → v = .int (i - 1 : Nat)) →
    ∃ s', (forX (yW (utQ F (n + 1))) (.it k) (escPass (yW (utQ F (n + 1)))) m (v, e) >>= fun v =>
        if v.2 = true then (do yieldE (yW (utQ F (n + 1))) v.1 (.str (cs "\\")); return V.none) else return V.none : JM St V V) s = (.ok .none, s') ∧
      s'.log = ((escL i e t).map pr).reverse ++ s.log
  | [], i, e, m, v, s, hk, hs, hm, hv => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    rw [forX]
    simp only [bind_run]
    rw [show (yW (utQ F (n + 1))).next = tapeNext from rfl, next_nil hs]
    cases e with
    | false => exact ⟨s, rfl, by simp [escL]⟩
    | true => rw [hv rfl]; exact ⟨{ s with log := pr (i - 1, [92]) :: s.log }, rfl, by simp [escL]⟩
  | c :: t, i, e, m, v, s, hk, hs, hm, hv => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    rw [List.zipIdx_cons, List.map_cons] at hs
    let s1 : St := { s with its := s.its.set k ((t.zipIdx (i + 1)).map fun p => .tup (.chain [.int p.2, .str [p.1]])) }
    have step : ∀ (e' : Bool) (s2 : St), escPass (yW (utQ F (n + 1))) (v, e) (.tup (.chain [.int i, .str [c]])) s1 = (.ok (.int i, e'), s2) → s2.its = s1.its →
        s2.log = ((escL i e (c :: t)).map pr).reverse ++ s.log ∨ True → 
        ∃ s', (forX (yW (utQ F (n + 1))) (.it k) (escPass (yW (utQ F (n + 1)))) (m + 1) (v, e) >>= fun v =>
          if v.2 = true then (do yieldE (yW (utQ F (n + 1))) v.1 (.str (cs "\\")); return V.none) else return V.none : JM St V V) s = (.ok .none, s') ∧
          s'.log = ((escL (i + 1) e' t).map pr).reverse ++ s2.log := by
      intro e' s2 h1 h2 _
      obtain ⟨s', a, b⟩ := esc_loop F n k t (i + 1) e' m (.int i) s2 (by rw [h2]; simpa [s1] using hk) (by rw [h2]; exact its_set hk) (by simp at hm; omega) (fun _ => rfl)
      refine ⟨s', ?_, b⟩
      rw [forX]
      simp only [bind_run] at a ⊢
      rw [show (yW (utQ F (n + 1))).next = tapeNext from rfl, next_cons hs]
      dsimp only
      simp only [bind_run]
      rw [show escPass (yW (utQ F (n + 1))) (v, e) (.tup (.chain [.int i, .str [c]])) _ = _ from h1]
      exact a
    cases e with
    | true =>
      obtain ⟨s', a, b⟩ := step false { s1 with log := pr (i, [92, c]) :: s1.log } rfl rfl (.inr trivial)
      exact ⟨s', a, by rw [b]; simp [escL, s1]⟩
    | false =>
      by_cases h : c = 92
      · subst h
        obtain ⟨s', a, b⟩ := step true s1 rfl rfl (.inr trivial)
        exact ⟨s', a, by rw [b]; simp [escL, s1]⟩
      · obtain ⟨s', a, b⟩ := step false { s1 with log := pr (i, [c]) :: s1.log } (by
          unfold escPass
          rw [bind_run, show (yW (utQ F (n + 1))).unpack2 (.tup (.chain [.int i, .str [c]])) s1 = (.ok (.int i, .str [c]), s1) from rfl]
          dsimp only
          simp only [Bool.false_eq_true, ite_false]
          show (eqX (yW (utQ F (n + 1))) (.str [c]) (.str (cs "\\")) >>= _) s1 = _
          rw [bind_run, show eqX (yW (utQ F (n + 1))) (.str [c]) (.str (cs "\\")) s1 = _ from u_eq F n s1 [c] (cs "\\")]
          have : decide ([c] = cs "\\") = false := by rw [show cs "\\" = [92] by decide]; simp [h]
          rw [this]; rfl) rfl (.inr trivial)
        exact ⟨s', a, by rw [b]; simp [escL, h, s1]⟩

theorem yields_ok (F n : Nat) (t : PStr) (h : t.length < F) (s : St) :
    yields (utQ F (n + 1)) F (.str t) s = (.ok (.list (.chain ((escL 0 false t).map pr))), s) := by
  obtain ⟨s', a, b⟩ := esc_loop F n 0 t 0 false F (.int 0) { tape := [], its := [(t.zipIdx).map fun p => .tup (.chain [.int p.2, .str [p.1]])] } (by simp) rfl h (by simp)
  have e : iterEscP F (yW (utQ F (n + 1))) (.str t) { tape := [] } = (.ok .none, s') := by
    show inGen _ (escBody (yW (utQ F (n + 1))) F (V.str t)) { tape := [] } = _
    unfold inGen tryX escBody
    have : (do
        let it ← (yW (utQ F (n + 1))).op .iter [← g (yW (utQ F (n + 1))) "enumerate" [.str t]]
        let v ← forX (yW (utQ F (n + 1))) it (escPass (yW (utQ F (n + 1)))) F ((yW (utQ F (n + 1))).int 0, false)
        if v.2 then
          yieldE (yW (utQ F (n + 1))) v.1 ((yW (utQ F (n + 1))).str (cs "\\"))
          return (yW (utQ F (n + 1))).none
        else return (yW (utQ F (n + 1))).none : JM St V V) { tape := [] } = (.ok .none, s') := by
      rw [bind_run]
      show ((yW (utQ F (n + 1))).op .iter [.list (.chain (t.zipIdx.map fun p => .tup (.chain [.int p.2, .str [p.1]])))] >>= _) _ = _
      rw [bind_run]
      have : (yW (utQ F (n + 1))).op .iter [.list (.chain (t.zipIdx.map fun p => .tup (.chain [.int p.2, .str [p.1]])))] { tape := [] } =
          (.ok (.it 0), { tape := [], its := [(t.zipIdx).map fun p => .tup (.chain [.int p.2, .str [p.1]])] }) := by
        show ((.ok (.it 0), { tape := [], its := [] ++ [(V.chain _).items] }) : Out St V V) = _
        rw [items_chain]; rfl
      rw [this]; exact a
    rw [this]
  show (match iterEscP F (yW (utQ F (n + 1))) (.str t) { tape := [] } with
    | (.ok _, s') => ((.ok (.list (.chain s'.log.reverse)), s) : Out St V V)
    | (.error e, _) => (.error e, s)) = _
  rw [e]
  show ((.ok (.list (.chain s'.log.reverse)), s) : Out St V V) = _
  rw [b]; simp

/-! ### Loops over a list -/

theorem for_vals {β δ : Type} (W : XWorld St V) (hW : W.next = tapeNext) (body : β → V → JM St V β) (enc : δ → β) (f : δ → V → δ) (k : Nat) :
    ∀ (l : List V) (d : δ) (m : Nat) (s : St), (∀ d x s, x ∈ l → body (enc d) x s = (.ok (enc (f d x)), s)) → k < s.its.length → s.its.getD k [] = l → l.length < m →
    ∃ s', forX W (.it k) body m (enc d) s = (.ok (enc (l.foldl f d)), s')
  | [], d, m, s, _, _, hs, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    exact ⟨s, by rw [forX, bind_run, hW, next_nil hs]; rfl⟩
  | a :: l, d, m, s, hb, hk, hs, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    obtain ⟨s', e⟩ := for_vals W hW body enc f k l (f d a) m { s with its := s.its.set k l } (fun d x s hx => hb d x s (List.mem_cons_of_mem _ hx)) (by simpa using hk) (its_set hk) (by simp at hm; omega)
    refine ⟨s', ?_⟩
    rw [forX, bind_run, hW, next_cons hs]
    dsimp only
    rw [bind_run, hb d a _ (by simp)]
    exact e

/-! ### `_strip_quoted_realnames` -/

theorem esc_plain : ∀ (u : PStr) (i : Nat), 92 ∉ u → ∀ x ∈ escL i false u, ∃ c ∈ u, x.2 = [c]
  | [], _, _, x, hx => by cases hx
  | c :: u, i, h, x, hx => by
    have hc : c ≠ 92 := fun e => h (by simp [e])
    simp only [escL, hc, ite_false, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨c, by simp, rfl⟩
    · obtain ⟨d, hd, e⟩ := esc_plain u (i + 1) (fun e => h (List.mem_cons_of_mem _ e)) x hx
      exact ⟨d, List.mem_cons_of_mem _ hd, e⟩
theorem esc_quoted : ∀ (q r : PStr) (i : Nat), ∃ m, escL i false (escT2 q ++ r) = m ++ escL (i + (escT2 q).length) false r ∧ ∀ x ∈ m, x.2 ≠ [34]
  | [], r, i => ⟨[], rfl, by simp⟩
  | c :: q, r, i => by
    by_cases h : c = 92 ∨ c = 34
    · obtain ⟨m, e, hm⟩ := esc_quoted q r (i + 2)
      have e2 : escT2 (c :: q) = 92 :: c :: escT2 q := by simp [escT2, h]
      refine ⟨(i + 1, [92, c]) :: m, ?_, fun x hx => ?_⟩
      · rw [e2]
        show escL i false (92 :: c :: (escT2 q ++ r)) = _
        simp only [escL, ite_true, e, List.cons_append, List.length_cons]
        rw [show i + ((escT2 q).length + 1 + 1) = i + 2 + (escT2 q).length by omega]
      · rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · exact hm x hx
    · obtain ⟨m, e, hm⟩ := esc_quoted q r (i + 1)
      have e2 : escT2 (c :: q) = c :: escT2 q := by simp [escT2, h]
      rw [not_or] at h
      refine ⟨(i, [c]) :: m, ?_, fun x hx => ?_⟩
      · rw [e2]
        show escL i false (c :: (escT2 q ++ r)) = _
        simp only [escL, h.1, ite_false, e, List.cons_append, List.length_cons]
        rw [show i + ((escT2 q).length + 1) = i + 1 + (escT2 q).length by omega]
      · rcases List.mem_cons.1 hx with rfl | hx
        · simpa using h.2
        · exact hm x hx

abbrev SV := Int × Option Int × List PStr
def encS (d : SV) : V × V × List V := (.int d.1, (match d.2.1 with | none => .none | some i => .int i), strs d.2.2)
def stripF (t : PStr) (d : SV) : V → SV
  | .tup (.cons (.int p) (.cons (.str c) _)) => if c = [34] then match d.2.1 with
      | none => (d.1, some p, d.2.2)
      | some o => (p + 1, none, if d.1 ≠ o then d.2.2 ++ [pySlice t d.1 o] else d.2.2)
    else d
  | _ => d

theorem strip_pass (F n : Nat) (t : PStr) (d : SV) (p : Nat × PStr) (s : St) :
    stripPass (utQ F (n + 1)) (.str t) (encS d) (pr p) s = (.ok (encS (stripF t d (pr p))), s) := by
  obtain ⟨st, op, res⟩ := d
  obtain ⟨i, c⟩ := p
  unfold stripPass encS
  dsimp only
  rw [bind_run, show (utQ F (n + 1)).unpack2 (pr (i, c)) s = (.ok (.int i, .str c), s) from rfl]
  dsimp only
  rw [bind_run, show eqX (utQ F (n + 1)) (.str c) ((utQ F (n + 1)).str (cs "\"")) s = _ from u_eq F n s c (cs "\"")]
  have q : cs "\"" = [34] := by decide
  rw [q]
  by_cases h : c = [34]
  · subst h
    cases op with
    | none => rfl
    | some o =>
      show ((cmpB (utQ F (n + 1)) "!=" (.int st) (.int o)) >>= _) s = _
      rw [bind_run, show cmpB (utQ F (n + 1)) "!=" (.int st) (.int o) s = (.ok (decide (st ≠ o)), s) from rfl]
      by_cases e : st = o
      · subst e; simp [stripF, pr, V.chain]; rfl
      · simp [stripF, pr, V.chain, e, strs]; rfl
  · simp [h, stripF, pr, V.chain]; rfl

theorem fold_id (t : PStr) (d : SV) : ∀ (L : List (Nat × PStr)), (∀ x ∈ L, x.2 ≠ [34]) → (L.map pr).foldl (stripF t) d = d
  | [], _ => rfl
  | x :: L, h => by
    rw [List.map_cons, List.foldl_cons]
    have : stripF t d (pr x) = d := by simp [stripF, pr, V.chain, h x (by simp)]
    rw [this]; exact fold_id t d L fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- What is left of a text: all of it without a quote, and what follows a quoted string that it begins with. -/
def Left (t u : PStr) : Prop := (34 ∉ t ∧ u = t) ∨ ∃ q, t = 34 :: (escT2 q ++ 34 :: u) ∧ 34 ∉ u ∧ 92 ∉ u ∧ u ≠ []

theorem has_quote (F n : Nat) (t : PStr) (s : St) : inB (utQ F (n + 1)) (.str (cs "\"")) (.str t) s = (.ok (decide (34 ∈ t)), s) := by
  show ((.ok (findT [34] t).isSome, s) : Out St V Bool) = _
  rw [find1P]; simp

theorem iter_list (F n : Nat) (l : List V) (s : St) : (utQ F (n + 1)).op .iter [.list (.chain l)] s = (.ok (.it s.its.length), { s with its := s.its ++ [l] }) := by
  show ((.ok (.it s.its.length), { s with its := s.its ++ [(V.chain l).items] }) : Out St V V) = _
  rw [items_chain]

theorem escL_len : ∀ (t : PStr) (i : Nat) (e : Bool), (escL i e t).length ≤ t.length + 1
  | [], i, e => by cases e <;> simp [escL]
  | c :: t, i, true => by have := escL_len t (i + 1) false; simp [escL]; omega
  | c :: t, i, false => by
    have h1 := escL_len t (i + 1) false
    have h2 := escL_len t (i + 1) true
    simp only [escL]; split <;> simp <;> omega

theorem strip_ok (F n : Nat) (t u : PStr) (h : Left t u) (hF : t.length + 1 < F) (hs : (t.length : Int) ≤ ssizeMax) (s : St) :
    ∃ s', stripP F (utQ F (n + 2)) (.str t) s = (.ok (.str u), s') := by
  unfold stripP
  rw [bind_run, show inB (utQ F (n + 2)) ((utQ F (n + 2)).str (cs "\"")) (.str t) s = _ from has_quote F (n + 1) t s]
  rcases h with ⟨h, rfl⟩ | ⟨q, ht, h1, h2, h3⟩
  · simp only [h, decide_false]; exact ⟨s, rfl⟩
  · have mem : 34 ∈ t := by rw [ht]; simp
    simp only [mem, decide_true, ite_true]
    obtain ⟨m, em, hm⟩ := esc_quoted q (34 :: u) 1
    let k := (escT2 q).length
    have eL : escL 0 false t = (0, [34]) :: (m ++ (1 + k, [34]) :: escL (1 + k + 1) false u) := by
      rw [ht]
      show (if (34 : Nat) = 92 then _ else (0, [34]) :: escL 1 false (escT2 q ++ 34 :: u)) = _
      rw [if_neg (by decide), em]
      show _ = (0, [34]) :: (m ++ escL (1 + k) false (34 :: u))
      rfl
    have hu : ∀ x ∈ escL (1 + k + 1) false u, x.2 ≠ [34] := fun x hx e => by
      obtain ⟨c, hc, e'⟩ := esc_plain u _ h2 x hx
      rw [e'] at e; cases e; exact h1 hc
    have fold : ((escL 0 false t).map pr).foldl (stripF t) (0, none, []) = (((1 + k : Nat) : Int) + 1, none, []) := by
      rw [eL, List.map_cons, List.foldl_cons, List.map_append, List.foldl_append]
      rw [show stripF t (0, none, []) (pr (0, [34])) = (0, some 0, []) from rfl, fold_id t _ m hm, List.map_cons, List.foldl_cons]
      rw [show stripF t (0, some 0, []) (pr (1 + k, [34])) = (((1 + k : Nat) : Int) + 1, none, []) from rfl, fold_id t _ _ hu]
    let s1 : St := { s with its := s.its ++ [(escL 0 false t).map pr] }
    obtain ⟨s', e⟩ := for_vals (utQ F (n + 2)) rfl (stripPass (utQ F (n + 2)) (.str t)) encS (stripF t) s.its.length ((escL 0 false t).map pr) (0, none, []) F s1
      (fun d x s hx => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx; exact strip_pass F (n + 1) t d p s) (by simp [s1]) (by simp [s1])
      (by rw [List.length_map]; have := escL_len t 0 false; omega)
    rw [fold] at e
    refine ⟨s', ?_⟩
    rw [bind_run, show g (utQ F (n + 2)) "_iter_escaped_chars" [.str t] s = _ from yields_ok F n t (by omega) s]
    dsimp only
    rw [bind_run, iter_list F (n + 1)]
    dsimp only
    rw [bind_run, show forX (utQ F (n + 2)) (.it s.its.length) (stripPass (utQ F (n + 2)) (.str t)) F ((utQ F (n + 2)).int 0, (utQ F (n + 2)).none, []) _ = _ from e]
    dsimp only
    rw [bind_run, show g (utQ F (n + 2)) "len" [.str t] s' = (.ok (.int t.length), s') from rfl]
    dsimp only
    have len : t.length = k + 2 + u.length := by rw [ht]; simp [k]; omega
    have up := List.length_pos_iff.2 h3
    rw [bind_run, show cmpB (utQ F (n + 2)) "<" (encS (((1 + k : Nat) : Int) + 1, none, [])).1 (.int t.length) s' = (.ok (decide (((1 + k : Nat) : Int) + 1 < t.length)), s') from rfl]
    have lt : ((1 + k : Nat) : Int) + 1 < t.length := by omega
    simp only [lt, decide_true, ite_true]
    rw [bind_run, show (utQ F (n + 2)).op .slice [.str t, (encS (((1 + k : Nat) : Int) + 1, none, [])).1, (utQ F (n + 2)).none] s' = (.ok (.str (pySlice t (((1 + k : Nat) : Int) + 1) t.length)), s') from rfl]
    dsimp only
    have sl : pySlice t (((1 + k : Nat) : Int) + 1) t.length = u := by
      rw [show (((1 + k : Nat) : Int) + 1) = ((k + 2 : Nat) : Int) by omega, slice_nat t (k + 2) t.length (by omega) (by omega)]
      rw [List.take_of_length_le (by simp)]
      rw [ht, show 34 :: (escT2 q ++ 34 :: u) = (34 :: (escT2 q ++ [34])) ++ u by simp]
      rw [List.drop_append_of_le_length (by simp [k]), List.drop_of_length_le (by simp [k])]; rfl
    rw [sl]; rfl

/-! ### `_check_parenthesis` and the two validations -/

theorem paren_loop (F n k : Nat) : ∀ (L : List (Nat × PStr)) (m : Nat) (s : St), (∀ x ∈ L, x.2 ≠ [40] ∧ x.2 ≠ [41]) → k < s.its.length → s.its.getD k [] = L.map pr → L.length < m →
    ∃ s', whileX (parenPass (utQ F (n + 1)) (.it k)) m 0 s = (.ok (.bool true), s')
  | [], m, s, _, hk, hs, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    refine ⟨s, ?_⟩
    rw [whileX, bind_run]; unfold parenPass
    rw [bind_run, show (utQ F (n + 1)).next = tapeNext from rfl, next_nil hs]; rfl
  | x :: L, m, s, h, hk, hs, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    obtain ⟨s', e⟩ := paren_loop F n k L m { s with its := s.its.set k (L.map pr) } (fun y hy => h y (List.mem_cons_of_mem _ hy)) (by simpa using hk) (its_set hk) (by simp at hm; omega)
    refine ⟨s', ?_⟩
    rw [whileX, bind_run]
    have p : parenPass (utQ F (n + 1)) (.it k) 0 s = (.ok (.inl 0), { s with its := s.its.set k (L.map pr) }) := by
      unfold parenPass
      rw [bind_run, show (utQ F (n + 1)).next = tapeNext from rfl, next_cons (hs.trans (List.map_cons ..))]
      dsimp only
      rw [bind_run, show (utQ F (n + 1)).unpack2 (pr x) _ = (.ok (.int x.1, .str x.2), { s with its := s.its.set k (L.map pr) }) from rfl]
      dsimp only
      have q1 : decide (x.2 = cs "(") = false := decide_eq_false (h x (by simp)).1
      have q2 : decide (x.2 = cs ")") = false := decide_eq_false (h x (by simp)).2
      rw [bind_run, show eqX (utQ F (n + 1)) (.str x.2) ((utQ F (n + 1)).str (cs "(")) _ = _ from u_eq F n _ x.2 (cs "("), q1]
      simp only [Bool.false_eq_true, ite_false]
      rw [bind_run, show eqX (utQ F (n + 1)) (.str x.2) ((utQ F (n + 1)).str (cs ")")) _ = _ from u_eq F n _ x.2 (cs ")"), q2]
      rfl
    rw [p]; exact e

theorem check_ok (F n : Nat) (t u : PStr) (h : Left t u) (hu : 92 ∉ u ∧ 40 ∉ u ∧ 41 ∉ u) (hl : u.length ≤ t.length) (hF : t.length + 1 < F) (hs : (t.length : Int) ≤ ssizeMax) (s : St) :
    ∃ s', checkParenP F (utQ F (n + 3)) (.str t) s = (.ok (.bool true), s') := by
  obtain ⟨s1, e1⟩ := strip_ok F n t u h hF hs { tape := [] }
  obtain ⟨s2, e2⟩ := paren_loop F (n + 2) s.its.length (escL 0 false u) F { s with its := s.its ++ [(escL 0 false u).map pr] } (fun x hx => by
    obtain ⟨c, hc, e⟩ := esc_plain u 0 hu.1 x hx
    rw [e]; exact ⟨fun e => by cases e; exact hu.2.1 hc, fun e => by cases e; exact hu.2.2 hc⟩) (by simp) (by simp) (by have := escL_len u 0 false; omega)
  refine ⟨s2, ?_⟩
  unfold checkParenP
  have k1 : g (utQ F (n + 3)) "_strip_quoted_realnames" [.str t] s = (.ok (.str u), s) := by
    show ((stripP F (utQ F (n + 2)) (.str t) { tape := [] }).1, s) = _
    rw [e1]
  rw [bind_run, k1]
  dsimp only
  rw [bind_run, show g (utQ F (n + 3)) "_iter_escaped_chars" [.str u] s = _ from yields_ok F (n + 1) u (by omega) s]
  dsimp only
  rw [bind_run, iter_list F (n + 2)]
  exact e2

theorem pre_ok (F n : Nat) (t u : PStr) (h : Left t u) (hu : 92 ∉ u ∧ 40 ∉ u ∧ 41 ∉ u) (hl : u.length ≤ t.length) (hF : t.length + 1 < F) (hs : (t.length : Int) ≤ ssizeMax) (s : St) :
    g (utQ F (n + 5)) "_pre_parse_validation" [.list (.chain [.str t])] s = (.ok (.list (.chain [.str t])), s) := by
  obtain ⟨s1, e1⟩ := check_ok F n t u h hu hl hF hs { tape := [] }
  show ((preP F (utQ F (n + 4)) (.list (.chain [.str t])) { tape := [] }).1, s) = _
  obtain ⟨s2, e2⟩ := for_vals (utQ F (n + 4)) rfl (fun l v => do
    if ← (utQ F (n + 4)).truth (← g (utQ F (n + 4)) "_check_parenthesis" [v]) then return l ++ [v] else return l ++ [(utQ F (n + 4)).str (cs "('', '')")]) id
    (fun l v => l ++ [v]) 0 [.str t] [] F { tape := [], its := [[.str t]] } (fun d x s hx => by
      rw [List.mem_singleton] at hx; subst hx
      have k1 : g (utQ F (n + 4)) "_check_parenthesis" [.str t] s = (.ok (.bool true), s) := by
        show ((checkParenP F (utQ F (n + 3)) (.str t) { tape := [] }).1, s) = _
        rw [e1]
      rw [bind_run, k1]; rfl) (by simp) rfl (by simp; omega)
  unfold preP
  rw [bind_run, iter_list F (n + 3)]
  dsimp only
  rw [bind_run, show forX (utQ F (n + 4)) (.it ([] : List (List V)).length) _ F [] { tape := [], its := [] ++ [_] } = _ from e2]
  rfl

theorem post_ok (F n : Nat) (a b : PStr) (hb : 91 ∉ b) (hF : 1 < F) (s : St) :
    g (utQ F (n + 2)) "_post_parse_validation" [.list (.chain [pairV a b])] s = (.ok (.list (.chain [pairV a b])), s) := by
  show ((postP F (utQ F (n + 1)) (.list (.chain [pairV a b])) { tape := [] }).1, s) = _
  obtain ⟨s2, e2⟩ := for_vals (utQ F (n + 1)) rfl (fun l v => do
    if ← inB (utQ F (n + 1)) ((utQ F (n + 1)).str (cs "[")) (← (utQ F (n + 1)).op .item [v, (utQ F (n + 1)).int 1]) then return l ++ [noPair (utQ F (n + 1))] else return l ++ [v]) id
    (fun l v => l ++ [v]) 0 [pairV a b] [] F { tape := [], its := [[pairV a b]] } (fun d x s hx => by
      rw [List.mem_singleton] at hx; subst hx
      rw [bind_run, show (utQ F (n + 1)).op .item [pairV a b, (utQ F (n + 1)).int 1] s = (.ok (.str b), s) from rfl]
      dsimp only
      have k1 : inB (utQ F (n + 1)) ((utQ F (n + 1)).str (cs "[")) (.str b) s = (.ok false, s) := by
        show ((.ok (findT [91] b).isSome, s) : Out St V Bool) = _
        rw [find1P]; simp [hb]
      rw [bind_run, k1]; rfl) (by simp) rfl (by simp; omega)
  unfold postP
  rw [bind_run, iter_list F n]
  dsimp only
  rw [bind_run, show forX (utQ F (n + 1)) (.it ([] : List (List V)).length) _ F [] { tape := [], its := [] ++ [_] } = _ from e2]
  rfl

/-! ### `parseaddr` on a text with one address -/

theorem parse_ok (F n : Nat) (t u a b : PStr) (strict : Bool) (h : Left t u) (hu : 92 ∉ u ∧ 40 ∉ u ∧ 41 ∉ u) (hl : u.length ≤ t.length) (hF : t.length + 1 < F)
    (hs : (t.length : Int) ≤ ssizeMax) (hb : 91 ∉ b) (r : ∃ s, addresses (2 * t.length + 2) (20 * t.length + 6) t = (.ok (.list (.chain [pairV a b])), s)) (s : St) :
    parseaddrP (utQ F (n + 5)) (.str t, .bool strict) s = (.ok (pairV a b), s) := by
  obtain ⟨s1, e⟩ := r
  have k : g (utQ F (n + 5)) "_AddressList" [.str t] s = (.ok (.cons (.glob "AddressList") (.list (.chain [pairV a b]))), s) := by
    show parsed t s = _
    unfold parsed; rw [e]
  unfold parseaddrP
  cases strict with
  | false =>
    show (g (utQ F (n + 5)) "_AddressList" [.str t] >>= _) s = _
    rw [bind_run, k]; rfl
  | true =>
    show (g (utQ F (n + 5)) "_pre_parse_validation" [.list (.chain [.str t])] >>= _) s = _
    rw [bind_run, pre_ok F n t u h hu hl hF hs s]
    show (g (utQ F (n + 5)) "_AddressList" [.str t] >>= _) s = _
    rw [bind_run, k]
    show (g (utQ F (n + 5)) "_post_parse_validation" [.list (.chain [pairV a b])] >>= _) s = _
    rw [bind_run, post_ok F (n + 3) a b hb (by omega) s]; rfl

/-! ### Words -/

theorem words_phrase : ∀ t : PStr, (∀ c ∈ t, c ∈ cs " \t\r\n" ∨ c ∉ phraseT) → Phrase (t ++ [32]) (wordsA t)
  | [], _ => .ws 32 [] [] (by decide) .nil
  | c :: t, h => by
    have ih := words_phrase t fun x hx => h x (List.mem_cons_of_mem _ hx)
    by_cases hc : c ∈ cs " \t\r\n"
    · have : wordsA (c :: t) = wordsA t := by rw [wordsA.eq_def]; simp only [hc, ite_true]
      rw [this]; exact .ws c _ _ hc ih
    have hp := (h c (by simp)).resolve_left hc
    cases t with
    | nil =>
      have : wordsA [c] = [[c]] := by rw [wordsA.eq_def]; simp only [hc, ite_false]
      rw [this]; exact .word [c] [32] [] (by simp) (by simpa using hp) (fun _ _ e => by cases e; decide) (.ws 32 [] [] (by decide) .nil)
    | cons d t =>
      by_cases hd : d ∈ cs " \t\r\n"
      · have : wordsA (c :: d :: t) = [c] :: wordsA (d :: t) := by rw [wordsA.eq_def]; simp only [hc, hd, ite_false, ite_true]
        rw [this]
        exact .word [c] (d :: t ++ [32]) _ (by simp) (by simpa using hp) (fun _ _ e => by cases e; exact fws_phrase _ hd) ih
      · have hq := (h d (by simp)).resolve_left hd
        have : wordsA (c :: d :: t) = match wordsA (d :: t) with | [] => [[c]] | l :: r => (c :: l) :: r := by rw [wordsA.eq_def]; simp only [hc, hd, ite_false]
        rw [this]
        generalize wordsA (d :: t) = L at ih ⊢
        generalize e : d :: t ++ [32] = T at ih
        show Phrase (c :: (d :: t ++ [32])) _
        rw [e]
        cases ih with
        | nil => cases e
        | ws x u l hx p => cases e; exact absurd hx hd
        | word w u l hw hw' st p =>
          exact .word (c :: w) u l (by simp) (fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ hp) (hw' x)) st p
        | quoted q u l hx p =>
          have := congrArg List.head? e
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at this
          subst this; exact absurd (by decide) hq

/-! ### `formataddr` -/

theorem atomA {a : PStr} (h : AtomA a) : Atom a := by
  have all : ∀ c < 128, c ∉ cs "()<>@,:;.\\\"[]" → UnicodeObj.isSpace c = false → c ∉ atomT := by decide
  exact ⟨h.1, fun c hc => ⟨all c (h.2 c hc).1 (h.2 c hc).2.1 (h.2 c hc).2.2, (h.2 c hc).2.2⟩⟩

theorem dotted_mem : ∀ (l : List PStr) (c : Nat), c ∈ dotted l → c = 46 ∨ ∃ a ∈ l, c ∈ a
  | [], c, h => by cases h
  | [a], c, h => .inr ⟨a, by simp, h⟩
  | a :: b :: l, c, h => by
    rw [dotted_cons] at h
    rcases List.mem_append.1 h with h | h
    · exact .inr ⟨a, by simp, h⟩
    rcases List.mem_cons.1 h with h | h
    · exact .inl h
    · rcases dotted_mem (b :: l) c h with h | ⟨x, hx, h⟩
      · exact .inl h
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- An address has no character that needs care. -/
theorem addr_chars {as ds : List PStr} (ha : ∀ a ∈ as, AtomA a) (hd : ∀ a ∈ ds, AtomA a) : ∀ c ∈ dotted as ++ 64 :: dotted ds, c < 128 ∧ c ∉ cs "()<>,:;\\\"[]" := by
  have one : ∀ l : List PStr, (∀ a ∈ l, AtomA a) → ∀ c ∈ dotted l, c < 128 ∧ c ∉ cs "()<>,:;\\\"[]" := by
    intro l hl c hc
    have sub : ∀ x ∈ cs "()<>,:;\\\"[]", x ∈ cs "()<>@,:;.\\\"[]" := by decide
    rcases dotted_mem l c hc with rfl | ⟨a, h, hc⟩
    · decide
    · exact ⟨((hl a h).2 c hc).1, fun x => ((hl a h).2 c hc).2.1 (sub c x)⟩
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact one as ha c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · decide
  · exact one ds hd c hc

theorem enc_ok (F n : Nat) (t : PStr) (h : ∀ c ∈ t, c < 128) (s : St) : (utQ F (n + 1)).op (.meth "encode") [.str t, .str (cs "ascii")] s = (.ok (.bytes t), s) := by
  have a : t.all (· < 128) = true := by simpa using h
  have key : ∀ x : JM St V V, (if cs "ascii" = cs "ascii" then if t.all (· < 128) = true then pure (V.bytes t) else raise encErr else x : JM St V V) s = (.ok (.bytes t), s) := fun x => by
    rw [if_pos rfl, if_pos a]; rfl
  exact key outside

theorem format_ok (F n : Nat) (name addr : PStr) (hn : ∀ c ∈ name, c < 128) (ha : ∀ c ∈ addr, c < 128) (s : St) :
    formataddrP (utQ F (n + 1)) (.tup (.chain [.str name, .str addr]), .str (cs "utf-8")) s =
      (.ok (.str (if name = [] then addr else (if Special name then 34 :: (escT2 name ++ [34]) else escT2 name) ++ 32 :: 60 :: (addr ++ [62]))), s) := by
  unfold formataddrP
  dsimp only
  rw [bind_run, show (utQ F (n + 1)).unpack2 (.tup (.chain [.str name, .str addr])) s = (.ok (.str name, .str addr), s) from rfl]
  dsimp only
  rw [bind_run, show (utQ F (n + 1)).op (.meth "encode") [.str addr, (utQ F (n + 1)).str (cs "ascii")] s = _ from enc_ok F n addr ha s]
  dsimp only
  rw [bind_run, show (utQ F (n + 1)).truth (.str name) s = (.ok (decide (name ≠ [])), s) from rfl]
  by_cases h : name = []
  · subst h; rfl
  simp only [h, ne_eq, not_false_eq_true, decide_true, ite_true, ite_false]
  have asc : isAscii (utQ F (n + 1)) (.str name) s = (.ok true, s) := by
    unfold isAscii tryX
    rw [bind_run, show (utQ F (n + 1)).op (.meth "encode") [.str name, (utQ F (n + 1)).str (cs "ascii")] s = _ from enc_ok F n name hn s]; rfl
  rw [bind_run, asc]
  simp only [ite_true]
  have sp : name.any specialT.contains = decide (Special name) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp [Special, specialT]
  rw [bind_run, show g (utQ F (n + 1)) "specialsre.search" [.str name] s = (.ok (if name.any specialT.contains = true then .bool true else .none), s) from rfl, sp]
  have e1 : cs "\"" = [34] := by decide
  have e2 : cs " <" = [32, 60] := by decide
  have e3 : cs ">" = [62] := by decide
  by_cases q : Special name
  · simp only [q, decide_true, ite_true]
    show ((.ok (.str (cs "\"" ++ escT2 name ++ cs "\"" ++ cs " <" ++ addr ++ cs ">")), s) : Out St V V) = _
    rw [e1, e2, e3]; simp
  · simp only [q, decide_false, Bool.false_eq_true, ite_false]
    show ((.ok (.str ([] ++ escT2 name ++ [] ++ cs " <" ++ addr ++ cs ">")), s) : Out St V V) = _
    rw [e2, e3]; simp

theorem escT2_len (t : PStr) : t.length ≤ (escT2 t).length ∧ (escT2 t).length ≤ 2 * t.length := by
  induction t with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons c t ih =>
    by_cases h : c = 92 ∨ c = 34
    · rw [show escT2 (c :: t) = 92 :: c :: escT2 t by simp [escT2, h]]; simp; omega
    · rw [show escT2 (c :: t) = c :: escT2 t by simp [escT2, h]]; simp; omega
theorem escT2_id : ∀ t : PStr, (∀ c ∈ t, c ≠ 92 ∧ c ≠ 34) → escT2 t = t
  | [], _ => rfl
  | c :: t, h => by
    have := h c (by simp)
    rw [show escT2 (c :: t) = c :: escT2 t by simp [escT2, this.1, this.2], escT2_id t fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem pairLaw_proven : PairLaw := by
  intro F n name as ds strict s s' hn hcr na ha nd hd addr hF hs
  have eaddr : addr = dotted as ++ 64 :: dotted ds := by
    show joinT (cs ".") as ++ cs "@" ++ joinT (cs ".") ds = _
    rw [show cs "." = [46] by decide, show cs "@" = [64] by decide]; simp [dotted]
  rw [show cs " " = [32] by decide]
  have ch := addr_chars ha hd
  rw [← eaddr] at ch
  have no : ∀ {x : Nat}, x ∈ cs "()<>,:;\\\"[]" → x ∉ addr := fun hx h => (ch _ h).2 hx
  have ha' := fun a h => atomA (ha a h)
  have hd' := fun a h => atomA (hd a h)
  refine ⟨_, s, s', format_ok F (n + 4) name addr hn (fun c h => (ch c h).1) s, ?_⟩
  by_cases h0 : name = []
  · subst h0
    rw [if_pos rfl]
    have : ¬ Special [] := by simp [Special]
    rw [if_neg this]
    refine parse_ok F n addr addr [] addr strict (.inl ⟨no (by decide), rfl⟩) ⟨no (by decide), no (by decide), no (by decide)⟩ (Nat.le_refl _) (by omega) (by simp at hs; omega) (no (by decide)) ?_ s'
    have := read_bare na ha' nd hd' addr eaddr (by simp at hs; omega)
    rwa [← eaddr] at this
  rw [if_neg h0]
  have tail : ∀ {x : Nat}, x ∈ cs "()\\\"[]" → x ∉ 32 :: 60 :: (addr ++ [62]) := fun {x} hx h => by
    have all : ∀ x ∈ cs "()\\\"[]", x ≠ 32 ∧ x ≠ 60 ∧ x ≠ 62 ∧ x ∈ cs "()<>,:;\\\"[]" := by decide
    obtain ⟨a, b, c, d⟩ := all x hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h
    · exact a h
    · exact b h
    · exact no d h
    · exact c h
  have len := escT2_len name
  by_cases sp : Special name
  · rw [if_pos sp, if_pos sp]
    refine parse_ok F n _ (32 :: 60 :: (addr ++ [62])) name addr strict (.inr ⟨name, by simp, tail (by decide), tail (by decide), by simp⟩) ⟨tail (by decide), tail (by decide), tail (by decide)⟩
      (by simp; omega) (by simp; omega) (by simp at hs ⊢; omega) (no (by decide)) ?_ s'
    have := read_pair na ha' nd hd' (.quoted name [32] [] (hcr sp) (.ws 32 [] [] (by decide) .nil)) (34 :: (escT2 name ++ [34]) ++ 32 :: 60 :: (addr ++ [62])) (by rw [eaddr]; simp) (by simp at hs ⊢; omega)
    rwa [← eaddr] at this
  · have plain : ∀ c ∈ name, c ∉ cs "][\\()<>@,:;\"." := fun c hc h => sp ⟨c, hc, h⟩
    have id : escT2 name = name := escT2_id name fun c hc => ⟨fun e => plain c hc (by rw [e]; decide), fun e => plain c hc (by rw [e]; decide)⟩
    rw [if_neg sp, if_neg sp, id]
    have nm : ∀ {x : Nat}, x ∈ cs "()\\\"[]" → x ∉ name ++ 32 :: 60 :: (addr ++ [62]) := fun {x} hx h => by
      have all : ∀ x ∈ cs "()\\\"[]", x ∈ cs "][\\()<>@,:;\"." := by decide
      exact (List.mem_append.1 h).elim (fun h => plain x h (all x hx)) (tail hx)
    refine parse_ok F n _ (name ++ 32 :: 60 :: (addr ++ [62])) (joinT [32] (wordsA name)) addr strict (.inl ⟨nm (by decide), rfl⟩) ⟨nm (by decide), nm (by decide), nm (by decide)⟩
      (Nat.le_refl _) (by simp; omega) (by simp at hs ⊢; omega) (no (by decide)) ?_ s'
    have all : ∀ c ∈ phraseT, c ∈ cs " \t\r\n" ∨ c ∈ cs "][\\()<>@,:;\"." := by decide
    have := read_pair na ha' nd hd' (words_phrase name fun c hc => by
      by_cases h : c ∈ phraseT
      · exact .inl ((all c h).resolve_right (plain c hc))
      · exact .inr h) (name ++ 32 :: 60 :: (addr ++ [62])) (by rw [eaddr]; simp) (by simp at hs ⊢; omega)
    rwa [← eaddr] at this

end PyLean.TextLibs.Em
