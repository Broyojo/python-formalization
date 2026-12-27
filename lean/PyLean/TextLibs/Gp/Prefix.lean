import PyLean.TextLibs.Gp.Law

/-!
`_commonprefix(m)` gives the longest common prefix of the items of `m`: for lists and tuples of `str`, of `bytes`, and of lists or tuples of
`str` (the parts of paths), with the built-in `min`, `max`, `map`, `tuple` and `os.fspath` (the world `real` of Tape.lean).
-/

namespace PyLean.TextLibs.Gp

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### The order of lists -/

/-- `lt` is a strict total order. -/
structure Total {α : Type} (lt : α → α → Bool) : Prop where
  irrefl : ∀ a, lt a a = false
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true
  total : ∀ a b, a ≠ b → lt a b = true ∨ lt b a = true

section
variable {α : Type} [DecidableEq α] {lt : α → α → Bool}

theorem lex_total (h : Total lt) : Total (lexLt lt) where
  irrefl a := by induction a with
    | nil => rfl
    | cons a l ih => simp [lexLt, ih]
  trans a := by
    induction a with
    | nil => intro b c h1 h2; cases b <;> cases c <;> simp_all [lexLt]
    | cons a l ih =>
      intro b c h1 h2
      cases b with
      | nil => simp [lexLt] at h1
      | cons b m =>
        cases c with
        | nil => simp [lexLt] at h2
        | cons c n =>
          simp only [lexLt] at h1 h2 ⊢
          by_cases e1 : a = b
          · subst e1; simp only [ite_true] at h1
            by_cases e2 : a = c
            · subst e2; simp only [ite_true] at h2 ⊢; exact ih _ _ h1 h2
            · simpa [e2] using h2
          · simp only [e1, ite_false] at h1
            by_cases e2 : b = c
            · subst e2; simpa [e1] using h1
            · simp only [e2, ite_false] at h2
              have h3 := h.trans _ _ _ h1 h2
              have : a ≠ c := by
                rintro rfl
                rw [h.irrefl] at h3; cases h3
              simpa [this] using h3
  total a := by
    induction a with
    | nil => intro b hb; cases b <;> simp_all [lexLt]
    | cons a l ih =>
      intro b hb
      cases b with
      | nil => exact .inr rfl
      | cons b m =>
        simp only [lexLt]
        by_cases e : a = b
        · subst e
          simpa using ih m (fun e => hb (by rw [e]))
        · simpa [e, Ne.symm e] using h.total a b e

/-- A prefix of two lists is one of every list between them. -/
theorem between (h : Total lt) : ∀ (p a b x : List α), p <+: a → p <+: b → lexLt lt x a = false → lexLt lt b x = false → p <+: x
  | [], _, _, x, _, _, _, _ => List.nil_prefix
  | c :: p, a, b, x, h1, h2, h3, h4 => by
    obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2
    cases x with
    | nil => simp [lexLt] at h3
    | cons d x =>
      simp only [List.cons_append, lexLt] at h3 h4
      by_cases e : d = c
      · subst e
        simp only [ite_true] at h3 h4
        exact List.cons_prefix_cons.2 ⟨rfl, between h p _ _ x (List.prefix_append _ _) (List.prefix_append _ _) h3 h4⟩
      · simp only [e, Ne.symm e, ite_false] at h3 h4
        rcases h.total d c e with h5 | h5
        · rw [h5] at h3; cases h3
        · rw [h5] at h4; cases h4

/-- What `min` keeps. -/
def least (lt : α → α → Bool) : α → List α → α
  | b, [] => b
  | b, x :: l => least lt (if lt x b then x else b) l

omit [DecidableEq α] in
theorem least_ok (h : Total lt) : ∀ (l : List α) (b : α), least lt b l ∈ b :: l ∧ ∀ x ∈ b :: l, lt x (least lt b l) = false
  | [], b => ⟨by simp [least], by simp [least, h.irrefl]⟩
  | y :: l, b => by
    obtain ⟨h1, h2⟩ := least_ok h l (if lt y b then y else b)
    have hb := h2 _ List.mem_cons_self
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [least]
      rcases List.mem_cons.1 h1 with e | e
      · rw [e]; split <;> simp
      · simp [e]
    · simp only [least]
      have hh : ∀ z, lt z (if lt y b then y else b) = false ∨ z = y ∨ z = b → True := fun _ _ => trivial
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · cases hyb : lt y x with
        | false => simpa [hyb] using hb
        | true =>
          simp only [hyb, ite_true] at hb ⊢
          cases h3 : lt x (least lt y l) with
          | false => rfl
          | true => rw [h.trans _ _ _ hyb h3] at hb; cases hb
      · cases hyb : lt x b with
        | true => simpa [hyb] using hb
        | false =>
          simp only [hyb, Bool.false_eq_true, ite_false] at hb ⊢
          cases h3 : lt x (least lt b l) with
          | false => rfl
          | true =>
            by_cases e : x = b
            · subst e; rw [hb] at h3; cases h3
            · rcases h.total x b e with h4 | h4
              · rw [h4] at hyb; cases hyb
              · rw [h.trans _ _ _ h4 h3] at hb; cases hb
      · exact h2 x (List.mem_cons_of_mem _ hx)

/-- The common part of the beginnings of two lists. -/
def common : List α → List α → List α
  | a :: l, b :: m => if a = b then a :: common l m else []
  | _, _ => []

theorem common_ok : ∀ a b : List α, common a b <+: a ∧ common a b <+: b ∧ ∀ p, p <+: a → p <+: b → p <+: common a b
  | [], b => ⟨by simp [common], by simp [common], fun p h _ => by simpa [common] using h⟩
  | a :: l, [] => ⟨by simp [common], by simp [common], fun p _ h => by simpa [common] using h⟩
  | a :: l, b :: m => by
    by_cases e : a = b
    · subst e
      obtain ⟨h1, h2, h3⟩ := common_ok l m
      refine ⟨by simpa [common] using h1, by simpa [common] using h2, fun p hp hq => ?_⟩
      cases p with
      | nil => simp
      | cons c p =>
        obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.1 hp
        simp only [common, ite_true]
        exact List.cons_prefix_cons.2 ⟨rfl, h3 p hp' (List.cons_prefix_cons.1 hq).2⟩
    · refine ⟨by simp [common, e], by simp [common, e], fun p hp hq => ?_⟩
      cases p with
      | nil => simp
      | cons c p =>
        obtain ⟨rfl, _⟩ := List.cons_prefix_cons.1 hp
        exact absurd (List.cons_prefix_cons.1 hq).1 e

/-- `r` is the longest common prefix of the lists. -/
def IsLcp (r : List α) (ls : List (List α)) : Prop := (∀ x ∈ ls, r <+: x) ∧ ∀ p, (∀ x ∈ ls, p <+: x) → p <+: r

theorem lcp_minmax (h : Total lt) (x : List α) (ls : List (List α)) :
    IsLcp (common (least (lexLt lt) x ls) (least (fun a b => lexLt lt b a) x ls)) (x :: ls) := by
  have T := lex_total h
  have T' : Total (fun a b => lexLt lt b a) := ⟨T.irrefl, fun a b c h1 h2 => T.trans _ _ _ h2 h1, fun a b e => T.total b a (Ne.symm e)⟩
  obtain ⟨m1, m2⟩ := least_ok T ls x
  obtain ⟨n1, n2⟩ := least_ok T' ls x
  obtain ⟨c1, c2, c3⟩ := common_ok (least (lexLt lt) x ls) (least (fun a b => lexLt lt b a) x ls)
  exact ⟨fun y hy => between h _ _ _ y c1 c2 (m2 y hy) (n2 y hy), fun p hp => c3 p (hp _ m1) (hp _ n1)⟩
end

/-! ### In the world -/

/-- A kind of sequence: the value of a list of items, and what the operations of the loop do with it. -/
structure Kind (α : Type) [DecidableEq α] (lt : α → α → Bool) where
  val : List α → V
  one : α → V
  total : Total lt
  iter : ∀ l s, real.op .iter [val l] s = newIter (l.map one) s
  item : ∀ (l : List α) (n : Nat) (h : n < l.length) s, (n : Int) ≤ ssizeMax → real.op .item [val l, .int n] s = (.ok (one l[n]), s)
  ne : ∀ a b s, real.prim "!=" [one a, one b] s = (.ok (.bool (decide (a ≠ b))), s)
  cut : ∀ (l : List α) (n : Nat) s, n ≤ l.length → real.op .slice [val l, .none, .int n] s = (.ok (val (l.take n)), s)
  less : ∀ a b, ltV (val a) (val b) = some (lexLt lt a b)

section
variable {α : Type} [DecidableEq α] {lt : α → α → Bool} (K : Kind α lt)

theorem best_min (s : St) : ∀ (ls : List (List α)) (b : List α), best "<" ltV (K.val b) (ls.map K.val) s = (.ok (K.val (least (lexLt lt) b ls)), s)
  | [], b => rfl
  | x :: ls, b => by
    simp only [List.map_cons, best, K.less, least]
    cases lexLt lt x b <;> exact best_min s ls _
theorem best_max (s : St) : ∀ (ls : List (List α)) (b : List α),
    best ">" (fun x b => ltV b x) (K.val b) (ls.map K.val) s = (.ok (K.val (least (fun a b => lexLt lt b a) b ls)), s)
  | [], b => rfl
  | x :: ls, b => by
    simp only [List.map_cons, best, K.less, least]
    by_cases h : lexLt lt b x = true
    · simp only [h, ite_true]; exact best_max s ls _
    · have h : lexLt lt b x = false := by simpa using h
      simp only [h, Bool.false_eq_true, ite_false]; exact best_max s ls _

omit K in
theorem next_it (k : Nat) (s : St) : real.next (.it k) s =
    (match s.its.getD k [] with | [] => (.ok none, s) | a :: l => (.ok (some a), { s with its := s.its.set k l })) := rfl

/-- The loop, at the index `i`: `a` and `b` agree before it, and the iterator `k` has the rest of `a`. -/
theorem loop_run (a b : List α) (hab : lexLt lt b a = false) (ha : (b.length : Int) ≤ ssizeMax) (k : Nat) : ∀ (r : List α) (i n : Nat) (s : St),
    a = a.take i ++ r → a.take i = b.take i → i ≤ a.length → i ≤ b.length → s.its[k]? = some (r.map K.one) → r.length < n →
    ∃ s', whileX (prefixPass real (K.val a) (K.val b) (.it k)) n i s = (.ok (K.val (a.take i ++ common r (b.drop i))), s') ∧ s'.log = s.log
  | r, i, 0, s, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | [], i, n + 1, s, h1, h2, h3, h4, h5, h6 => by
    have q : real.next (.it k) s = (.ok none, s) := by
      rw [next_it, List.getD_eq_getElem?_getD, h5]
      simp only [Option.getD_some, List.map_nil, List.map_cons]
    refine ⟨s, ?_, rfl⟩
    simp only [whileX, prefixPass, bind_run, q, pure_run, common]
    rw [← h1]
  | c :: r, i, n + 1, s, h1, h2, h3, h4, h5, h6 => by
    have q : real.next (.it k) s = (.ok (some (K.one c)), { s with its := s.its.set k (r.map K.one) }) := by
      rw [next_it, List.getD_eq_getElem?_getD, h5]
      simp only [Option.getD_some, List.map_nil, List.map_cons]
    have hi : i < a.length := by
      have := congrArg List.length h1
      simp only [List.length_append, List.length_take, List.length_cons] at this; omega
    have hib : i < b.length := by
      apply Nat.lt_of_le_of_ne h4
      intro e
      -- `b` would be a proper prefix of `a`
      have : b = a.take i := by rw [h2, e, List.take_length]
      have hb : ∀ (p : List α) (c : α) (r : List α), lexLt lt p (p ++ c :: r) = true := by
        intro p c r; induction p with
        | nil => rfl
        | cons d p ih => simpa [lexLt] using ih
      have h7 := hb b c r
      rw [this, ← h1, ← this, hab] at h7
      cases h7
    have hc : a[i] = c := by
      have : a[i]? = some c := by
        rw [h1, List.getElem?_append_right (by simp; omega)]
        simp [Nat.min_eq_left (Nat.le_of_lt hi)]
      rw [List.getElem?_eq_getElem hi] at this; exact Option.some.inj this
    let s1 : St := { s with its := s.its.set k (r.map K.one) }
    have q2 := K.item b i hib s1 (by omega)
    have q3 := K.ne c b[i] s1
    have q4 (c : Bool) (s : St) : real.truth (.bool c) s = (.ok c, s) := rfl
    have q5 := K.cut a i s1 (Nat.le_of_lt hi)
    have hbd : b.drop i = b[i] :: b.drop (i + 1) := List.drop_eq_getElem_cons hib
    have e0 : real.int = V.int := rfl
    have e1 : real.none = V.none := rfl
    by_cases e : c = b[i]
    · have ta : a.take (i + 1) = a.take i ++ [c] := by rw [List.take_add_one, List.getElem?_eq_getElem hi, hc]; rfl
      have tb : b.take (i + 1) = b.take i ++ [b[i]] := by rw [List.take_add_one, List.getElem?_eq_getElem hib]; rfl
      have hk : k < s.its.length := (List.getElem?_eq_some_iff.1 h5).1
      obtain ⟨s', h7, h8⟩ := loop_run a b hab ha k r (i + 1) n s1 (by rw [ta]; simpa using h1) (by rw [ta, tb, h2, e]) hi hib
        (by simp [s1, List.getElem?_set, hk]) (by simpa using h6)
      refine ⟨s', ?_, h8⟩
      have e' : decide (c ≠ b[i]) = false := by simp [e]
      rw [e'] at q3
      simp only [whileX, prefixPass, bind_run, q, e0, q2, q3, q4, s1, Bool.false_eq_true, ite_false, pure_run]
      rw [show whileX (prefixPass real (K.val a) (K.val b) (.it k)) n (i + 1) { s with its := s.its.set k (r.map K.one) } = _ from h7, ta, hbd]
      simp [common, e]
    · refine ⟨s1, ?_, rfl⟩
      have e' : decide (c ≠ b[i]) = true := by simp [e]
      rw [e'] at q3
      simp only [whileX, prefixPass, bind_run, q, e0, e1, q2, q3, q4, s1, ite_true, q5, pure_run]
      rw [hbd]; simp [common, e]

/-- Once `m` is a sequence of the values `x :: ls`. -/
theorem minmax_run (x : List α) (ls : List (List α)) (hl : ∀ y ∈ x :: ls, (y.length : Int) ≤ ssizeMax) (n : Nat) (hn : ∀ y ∈ x :: ls, y.length < n) (s : St)
    (m : V) (hm : seqItems m = (x :: ls).map K.val) : ∃ r s', (do
      let s1 ← g real "min" [m]
      let s2 ← g real "max" [m]
      let it ← real.op .iter [s1]
      whileX (prefixPass real s1 s2 it) n 0 : JM St V V) s = (.ok (K.val r), s') ∧ s'.log = s.log ∧ IsLcp r (x :: ls) := by
  have T := lex_total K.total
  have T' : Total (fun a b => lexLt lt b a) := ⟨T.irrefl, fun a b c h1 h2 => T.trans _ _ _ h2 h1, fun a b e => T.total b a (Ne.symm e)⟩
  have M := least_ok T ls x
  have N := least_ok T' ls x
  have q1 : g real "min" [m] s = best "<" ltV (K.val x) (ls.map K.val) s := by
    show realCall (.glob "min") [m] s = _
    simp only [realCall, hm, List.map_cons]
  have q2 : g real "max" [m] s = best ">" (fun x b => ltV b x) (K.val x) (ls.map K.val) s := by
    show realCall (.glob "max") [m] s = _
    simp only [realCall, hm, List.map_cons]
  let a := least (lexLt lt) x ls
  let b := least (fun a b => lexLt lt b a) x ls
  obtain ⟨s', h1, h2⟩ := loop_run K a b (M.2 _ N.1) (hl _ N.1) s.its.length a 0 n { s with its := s.its ++ [a.map K.one] }
    (by simp) (by simp) (Nat.zero_le _) (Nat.zero_le _) (by simp) (hn _ M.1)
  refine ⟨common a b, s', ?_, h2, lcp_minmax K.total x ls⟩
  have q3 : real.op .iter [K.val a] s = (.ok (.it s.its.length), { s with its := s.its ++ [a.map K.one] }) := K.iter a s
  simp only [bind_run, q1, best_min, q2, best_max, a, b, q3] at h1 ⊢
  rw [h1]; simp
end

theorem nat_total : Total natLt := ⟨by simp [natLt], by simp only [natLt, decide_eq_true_eq]; omega, by simp only [natLt, decide_eq_true_eq]; omega⟩

theorem items_chain (l : List V) : (V.chain l).items = l := by
  induction l with | nil => rfl | cons a l ih => simp [V.chain, V.items, ih]

theorem big_false {n : Nat} (h : (n : Int) ≤ ssizeMax) : tooBig (n : Int) = false := by
  have : ¬((n : Int) < ssizeMin ∨ (n : Int) > ssizeMax) := by
    have : ssizeMin < 0 := by decide
    omega
  simp only [tooBig, this, decide_false]

theorem itemAt_ok (l : List V) (n : Nat) (h : n < l.length) (hb : (n : Int) ≤ ssizeMax) (what : String) (s : St) : itemAt l n what s = (.ok l[n], s) := by
  simp only [itemAt, big_false hb, Bool.false_eq_true, ite_false]
  have : ¬((n : Int) < 0) := by omega
  simp [this, List.getElem?_eq_getElem h, pure_run]

theorem ne_ok (x y : V) (s : St) (h : tpCmp "ne" "ne" "!=" x y (fun i j => i ≠ j) = pure (.bool (decide (x ≠ y)))) :
    real.prim "!=" [x, y] s = (.ok (.bool (decide (x ≠ y))), s) := by
  show tpCmp "ne" "ne" "!=" x y (fun i j => i ≠ j) s = _
  rw [h]; rfl

theorem tup_items (l : List V) (n : Nat) (h : n ≤ l.length) : cut (V.chain l).items 0 n = l.take n := by
  simp only [cut, items_chain, bound0, boundN _ _ h, List.drop_zero, Nat.sub_zero]

/-- `str` and `bytes`. -/
def txtKind (b : Bool) : Kind Nat natLt where
  val := txt b
  one c := if b then .int c else .str [c]
  total := nat_total
  iter l s := by cases b <;> rfl
  item l n h s hb := by
    cases b
    · show (indexOf _ (.int n) >>= fun i => itemAt (l.map fun c => .str [c]) i "string") s = _
      have := itemAt_ok (l.map fun c => V.str [c]) n (by simpa using h) hb "string" s
      simpa [bind_run, indexOf, V.asInt, pure_run] using this
    · show (indexOf _ (.int n) >>= fun i => itemAt (l.map fun (c : Nat) => .int c) i "index") s = _
      have := itemAt_ok (l.map fun (c : Nat) => V.int c) n (by simpa using h) hb "index" s
      simpa [bind_run, indexOf, V.asInt, pure_run] using this
  ne a c s := by
    cases b
    · refine (ne_ok (.str [a]) (.str [c]) s rfl).trans ?_
      simp [V.str.injEq]
    · show tpCmp "ne" "ne" "!=" (.int a) (.int c) (fun i j => i ≠ j) s = _
      simp only [tpCmp, V.asInt, pure_run]
      have : ((a : Int) ≠ c) ↔ a ≠ c := by omega
      simp only [this]
  cut l n s h := by
    exact slice_to b l n h s
  less a c := by cases b <;> rfl

/-- Lists (`t` false) or tuples of `str`. -/
def parts (t : Bool) (l : List PStr) : V := if t then .tup (.chain (l.map .str)) else .list (.chain (l.map .str))

theorem lex_strs : ∀ a b : List PStr, lexLt (fun x y => match x, y with | V.str a, V.str b => lexLt natLt a b | _, _ => false) (a.map V.str) (b.map V.str) =
    lexLt (lexLt natLt) a b
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by simp only [List.map_cons, lexLt, V.str.injEq, lex_strs a b]

def partsKind (t : Bool) : Kind PStr (lexLt natLt) where
  val := parts t
  one := .str
  total := lex_total nat_total
  iter l s := by cases t <;> (show newIter (V.chain _).items s = _; rw [items_chain])
  item l n h s hb := by
    cases t
    · show (indexOf _ (.int n) >>= fun i => itemAt (V.chain (l.map .str)).items i "list") s = _
      rw [items_chain]
      have := itemAt_ok (l.map V.str) n (by simpa using h) hb "list" s
      simpa [bind_run, indexOf, V.asInt, pure_run] using this
    · show (indexOf _ (.int n) >>= fun i => itemAt (V.chain (l.map .str)).items i "tuple") s = _
      rw [items_chain]
      have := itemAt_ok (l.map V.str) n (by simpa using h) hb "tuple" s
      simpa [bind_run, indexOf, V.asInt, pure_run] using this
  ne a c s := by
    refine (ne_ok (.str a) (.str c) s rfl).trans ?_
    simp [V.str.injEq]
  cut l n s h := by
    have h2 := tup_items (l.map V.str) n (by simpa using h)
    cases t
    · show ((.ok (.list (.chain (cut (V.chain (l.map .str)).items 0 n))), s) : Out St V V) = _
      rw [h2, ← List.map_take]; rfl
    · show ((.ok (.tup (.chain (cut (V.chain (l.map .str)).items 0 n))), s) : Out St V V) = _
      rw [h2, ← List.map_take]; rfl
  less a c := by
    cases t <;> (show some (lexLt _ (V.chain _).items (V.chain _).items) = _; rw [items_chain, items_chain]; exact congrArg some (lex_strs a c))

/-- The sequence `m`, a list or a tuple. -/
def seqOf (t : Bool) (l : List V) : V := if t then .tup (.chain l) else .list (.chain l)

/-- `_commonprefix(m)` for a list or a tuple `m` of `str`, of `bytes`, of lists of `str` or of tuples of `str` (none longer than
`PY_SSIZE_T_MAX`, which is an invariant): for an empty one the empty `str`; else a value `r` of the kind of the items that is a prefix of
each of them, and of which every common prefix of them is a prefix. No operation of a script runs. -/
def LongestPrefix : Prop :=
  ∀ (t b : Bool) (s : St) (n : Nat),
    cprefixP n real (seqOf t []) s = (.ok (.str []), s) ∧
    (∀ ls : List PStr, ls ≠ [] → (∀ y ∈ ls, (y.length : Int) ≤ ssizeMax ∧ y.length < n) →
      ∃ r s', cprefixP n real (seqOf t (ls.map (txt b))) s = (.ok (txt b r), s') ∧ s'.log = s.log ∧ IsLcp r ls) ∧
    ∀ ls : List (List PStr), ls ≠ [] → (∀ y ∈ ls, (y.length : Int) ≤ ssizeMax ∧ y.length < n) →
      ∃ r s', cprefixP n real (seqOf t (ls.map (parts b))) s = (.ok (parts b r), s') ∧ s'.log = s.log ∧ IsLcp r ls

theorem fspath_all (b : Bool) (s : St) : ∀ ls : List PStr, allOf fspathV (ls.map (txt b)) s = (.ok (ls.map (txt b)), s)
  | [] => rfl
  | x :: ls => by
    have : fspathV (txt b x) s = (.ok (txt b x), s) := by cases b <;> rfl
    simp only [List.map_cons, allOf, bind_run, this, fspath_all b s ls, pure_run]

theorem longestPrefix_proven : LongestPrefix := by
  intro t b s n
  have tr (x : V) (l : List V) (s : St) : real.truth (seqOf t (x :: l)) s = (.ok true, s) := by cases t <;> rfl
  have it (x : V) (l : List V) (s : St) : real.op .item [seqOf t (x :: l), .int 0] s = (.ok x, s) := by cases t <;> rfl
  have e0 : real.int = V.int := rfl
  refine ⟨by cases t <;> rfl, fun ls hne hl => ?_, fun ls hne hl => ?_⟩
  · obtain ⟨x, ls, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨r, s', h1, h2, h3⟩ := minmax_run (txtKind b) x ls (fun y hy => (hl y hy).1) n (fun y hy => (hl y hy).2) s
      (.tup (.chain ((x :: ls).map (txt b)))) (by show (V.chain _).items = _; rw [items_chain]; rfl)
    refine ⟨r, s', ?_, h2, h3⟩
    have i1 (s : St) : real.isinst (txt b x) "list" s = (.ok false, s) := by cases b <;> rfl
    have i2 (s : St) : real.isinst (txt b x) "tuple" s = (.ok false, s) := by cases b <;> rfl
    have c1 (s : St) : g real "map" [real.glob "os.fspath", seqOf t ((x :: ls).map (txt b))] s = (.ok (.cons (.glob "map") (seqOf t ((x :: ls).map (txt b)))), s) := rfl
    have c2 (s : St) : g real "tuple" [.cons (.glob "map") (seqOf t ((x :: ls).map (txt b)))] s = (.ok (.tup (.chain ((x :: ls).map (txt b)))), s) := by
      show (allOf fspathV (seqItems (seqOf t ((x :: ls).map (txt b)))) >>= fun l => pure (V.tup (.chain l))) s = _
      have : seqItems (seqOf t ((x :: ls).map (txt b))) = (x :: ls).map (txt b) := by cases t <;> exact items_chain _
      rw [this, bind_run, fspath_all]; rfl
    simp only [List.map_cons] at c1 c2 h1 ⊢
    simp only [cprefixP, bind_run, tr, ite_true, e0, it, i1, i2, Bool.false_eq_true, ite_false, c1, c2]
    simp only [bind_run] at h1
    exact h1
  · obtain ⟨x, ls, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨r, s', h1, h2, h3⟩ := minmax_run (partsKind b) x ls (fun y hy => (hl y hy).1) n (fun y hy => (hl y hy).2) s
      (seqOf t ((x :: ls).map (parts b))) (by cases t <;> exact items_chain _)
    refine ⟨r, s', ?_, h2, h3⟩
    have i1 (s : St) : real.isinst (parts b x) "list" s = (.ok !b, s) := by cases b <;> rfl
    have i2 (s : St) : real.isinst (parts b x) "tuple" s = (.ok b, s) := by cases b <;> rfl
    simp only [List.map_cons] at h1 ⊢
    simp only [cprefixP, bind_run, tr, ite_true, e0, it, i1]
    simp only [bind_run] at h1
    cases b
    · simp only [Bool.not_false, ite_true, pure_run]; exact h1
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, i2, ite_true, pure_run]; exact h1

end PyLean.TextLibs.Gp
