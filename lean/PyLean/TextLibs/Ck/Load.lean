import PyLean.TextLibs.Ck.Tape
import PyLean.TextLibs.Ck.TextLaw

/-!
What `SimpleCookie.load` gives for the text that `SimpleCookie.output(header='', sep=';')` writes: the pairs `key=value` it was made of.
In the world `jar` the pattern, `_unquote`, `len` and `SimpleCookie.value_decode` are the real ones on texts, and a cookie writes down what is set.
-/

namespace PyLean.TextLibs.Ck

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp Rx
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### One pair -/

/-- What may follow a value: nothing, or a `;`. -/
def Stop (u : PStr) : Prop := u = [] ∨ ∃ w, u = 59 :: w
/-- Legal characters, and then nothing or a `;`. -/
def Dead (u : PStr) : Prop := ∃ l r, u = l ++ r ∧ (∀ c ∈ l, legalCh c = true) ∧ Stop r

theorem legal_lt {c : Nat} (h : legalCh c = true) : c < 256 := by
  simp only [legalCh, isLetter, isDigit, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · omega
  · omega
  · have : ∀ x ∈ cs "!#$%&'*+-.^_`|~:", x < 256 := by decide +kernel
    exact this c h
theorem legal_facts {c : Nat} (h : legalCh c = true) : keyCh c = true ∧ isSp c = false ∧ c ≠ 61 ∧ c ≠ 59 ∧ c ≠ 34 ∧ c ≠ 44 := by
  have : ∀ c < 256, legalCh c = true → keyCh c = true ∧ isSp c = false ∧ c ≠ 61 ∧ c ≠ 59 ∧ c ≠ 34 ∧ c ≠ 44 := by decide +kernel
  exact this c (legal_lt h) h
theorem val_of_key {c : Nat} (h : keyCh c = true) : valCh c = true := by simp [valCh, h]

/-- Built from classes without `;`. -/
def noSemi : Rx → Bool
  | .cls p | .upto p _ => !p 59
  | .seq a b | .alt a b => noSemi a && noSemi b
  | _ => false

theorem dead_cons {a : Nat} {t : PStr} (h : Dead (a :: t)) : a = 59 ∨ Dead t := by
  obtain ⟨l, r, e, hl, hr⟩ := h
  cases l with
  | nil =>
    rcases hr with rfl | ⟨w, rfl⟩
    · cases e
    · cases e; exact .inl rfl
  | cons b l => cases e; exact .inr ⟨l, r, rfl, fun c hc => hl c (List.mem_cons_of_mem _ hc), hr⟩

theorem dead_none : ∀ (r : Rx) (t : PStr) (c : Caps) (k : Cont), noSemi r = true → Dead t → (∀ u c, Dead u → k u c = none) → first r t c k = none
  | .cls p, [], c, k, _, _, _ => rfl
  | .cls p, a :: t, c, k, hr, ht, hk => by
    rw [cls_cons]
    split
    · rename_i ha
      rcases dead_cons ht with rfl | ht
      · simp [noSemi, ha] at hr
      · exact hk t c ht
    · rfl
  | .seq a b, t, c, k, hr, ht, hk => by
    simp only [noSemi, Bool.and_eq_true] at hr
    exact dead_none a t c _ hr.1 ht fun u c hu => dead_none b u c k hr.2 hu hk
  | .alt a b, t, c, k, hr, ht, hk => by
    simp only [noSemi, Bool.and_eq_true] at hr
    simp only [first, dead_none a t c k hr.1 ht hk, dead_none b t c k hr.2 ht hk, none_or]
  | .upto p n, t, c, k, hr, ht, hk => by
    have go : ∀ (n : Nat) (t : PStr), Dead t → uptoGo p k n t c = none := by
      intro n; induction n with
      | zero => intro t ht; cases t <;> exact hk _ _ ht
      | succ n ih =>
        intro t ht
        cases t with
        | nil => exact hk _ _ ht
        | cons a t =>
          simp only [uptoGo, hk _ c ht, or_none]
          split
          · rename_i ha
            rcases dead_cons ht with rfl | ht
            · simp [noSemi, ha] at hr
            · exact ih t ht
          · rfl
    exact go n t ht
  | .star _, _, _, _, hr, _, _ | .lazyPlus _, _, _, _, hr, _, _ | .opt _, _, _, _, hr, _, _ | .grpKey _, _, _, _, hr, _, _
  | .grpVal _, _, _, _, hr, _, _ | .eos, _, _, _, hr, _, _ => by simp [noSemi] at hr

/-- A legal text has no comma, so it does not begin with a date. -/
theorem no_date (t : PStr) (ht : Dead t) : dateAt t = none := by
  have : ∀ k, first dateRx t {} k = none := by
    intro k
    refine dead_none (.alt (.seq (rep isWord 3 6) (seqs (text "day"))) (rep isWord 3 3)) t {} _ (by decide +kernel) ht fun u c hu => ?_
    cases u with
    | nil => rfl
    | cons a u =>
      have : a ≠ 44 := by
        rintro rfl
        obtain ⟨l, r, e, hl, hr⟩ := hu
        cases l with
        | nil => rcases hr with rfl | ⟨w, rfl⟩ <;> cases e
        | cons b l => cases e; exact absurd (hl 44 (by simp)) (by decide)
      show (if (a == 44) = true then _ else none) = none
      rw [if_neg (by simpa using this)]
  simp only [dateAt, this]; rfl

theorem tail_stop {u : PStr} (h : Stop u) : tailEnd u = some (u.drop 1) := by
  rcases h with rfl | ⟨w, rfl⟩
  · rfl
  · rw [tailEnd_other 59 w (by decide)]; rfl

theorem run_all (p : Nat → Bool) (l r : PStr) (h : ∀ c ∈ l, p c = true) (hr : ∀ a u, r = a :: u → p a = false) :
    (l ++ r).takeWhile p = l ∧ (l ++ r).dropWhile p = r := by
  induction l with
  | nil =>
    cases r with
    | nil => exact ⟨rfl, rfl⟩
    | cons a u => simp [hr a u rfl]
  | cons a l ih =>
    have ha := h a (by simp)
    obtain ⟨h1, h2⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp [ha, h1, h2]

theorem closing_trans : ∀ (v u : PStr), Stop u → closing (v.flatMap transCh ++ 34 :: u) = some u
  | [], u, h => by rcases h with rfl | ⟨w, rfl⟩ <;> rfl
  | c :: v, u, h => by
    have ih := closing_trans v u h
    -- one character before a text that is not empty
    have step : ∀ (a : Nat) (t : PStr), a ≠ 34 → a ≠ 92 → t ≠ [] → closing (a :: t) = closing t := by
      intro a t h1 h2 h3
      cases t with
      | nil => exact absurd rfl h3
      | cons b t => simp [closing, h1, h2]
    have esc : ∀ (a : Nat) (t : PStr), a ≠ 10 → closing (92 :: a :: t) = closing t := by
      intro a t h1; simp [closing, h1]
    have hne : ∀ l : PStr, l ++ (v.flatMap transCh ++ 34 :: u) ≠ [] := by simp
    rw [List.flatMap_cons, List.append_assoc]
    unfold transCh
    split
    · rw [← ih]; exact esc 34 _ (by decide)
    · split
      · rw [← ih]; exact esc 92 _ (by decide)
      · rename_i h34 h92
        split
        · rename_i hc
          rw [← ih]
          refine (esc _ _ (by omega)).trans ?_
          refine (step _ _ (by omega) (by omega) (hne [_])).trans ?_
          exact step _ _ (by omega) (by omega) (hne [])
        · rw [← ih]; exact step _ _ h34 h92 (hne [])

theorem value_quote (v u : PStr) (h : Stop u) : valueAt (quoteT v ++ u) = some (quoteT v, u.drop 1) := by
  unfold quoteT
  split
  · rename_i hv
    obtain ⟨hne, hl⟩ := (legal_iff v).1 hv
    have hd : Dead (v ++ u) := ⟨v, u, rfl, hl, h⟩
    have hq : quotedAt (v ++ u) = none := by
      obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil hne
      have := (legal_facts (hl a (by simp))).2.2.2.2.1
      unfold quotedAt; split
      · rename_i e; cases e; exact absurd rfl this
      · rfl
    have hr := run_all valCh v u (fun c hc => val_of_key (legal_facts (hl c hc)).1) (by
      rintro a w rfl
      rcases h with h | ⟨w, h⟩ <;> cases h
      decide)
    unfold valueAt
    rw [hq, no_date _ hd, hr.1, hr.2, tail_stop h]; rfl
  · have e : [34] ++ v.flatMap transCh ++ [34] ++ u = 34 :: (v.flatMap transCh ++ 34 :: u) := by simp
    have hq : quotedAt (34 :: (v.flatMap transCh ++ 34 :: u)) = some ([34] ++ v.flatMap transCh ++ [34], u.drop 1) := by
      show (closing _).bind _ = _
      rw [closing_trans v u h, Option.bind_some, tail_stop h, ← e, between_app]; rfl
    unfold valueAt
    rw [e, hq]; rfl

theorem quote_head (v u : PStr) : (quoteT v ++ u).dropWhile isSp = quoteT v ++ u := by
  have : ∀ (a : Nat) (l : PStr), isSp a = false → (a :: l).dropWhile isSp = a :: l := fun a l h => by simp [h]
  unfold quoteT
  split
  · rename_i hv
    obtain ⟨hne, hl⟩ := (legal_iff v).1 hv
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact this a _ (legal_facts (hl a (by simp))).2.1
  · exact this 34 _ (by decide)

theorem keyFrom_cons (key : PStr) (c : Nat) (t : PStr) (h : keyCh c = true) : keyFrom key (c :: t) =
    (match eqAt t with
      | some (v, r) => some ({ key := some (key ++ [c]), val := some v }, r)
      | none => match tailEnd t with
        | some r => some ({ key := some (key ++ [c]) }, r)
        | none => keyFrom (key ++ [c]) t) := by
  show (if keyCh c then _ else none) = _
  rw [if_pos h]; rfl

theorem key_scan (q u : PStr) (hq : valueAt (q ++ u) = some (q, u.drop 1)) (hs : (q ++ u).dropWhile isSp = q ++ u) : ∀ (k key : PStr), k ≠ [] →
    (∀ c ∈ k, legalCh c = true) → keyFrom key (k ++ 61 :: (q ++ u)) = some ({ key := some (key ++ k), val := some q }, u.drop 1)
  | [], _, h, _ => absurd rfl h
  | [a], key, _, hl => by
    have ha := legal_facts (hl a (by simp))
    have : eqAt (61 :: (q ++ u)) = some (q, u.drop 1) := by
      unfold eqAt
      rw [List.dropWhile_cons, show isSp 61 = false by decide]
      simp only [Bool.false_eq_true, ite_false, hs, hq]; rfl
    rw [List.singleton_append, keyFrom_cons _ _ _ ha.1, this]
  | a :: b :: k, key, _, hl => by
    have ha := legal_facts (hl a (by simp))
    have hb := legal_facts (hl b (by simp))
    have h1 : eqAt (b :: k ++ 61 :: (q ++ u)) = none := by
      unfold eqAt
      rw [List.cons_append, List.dropWhile_cons, hb.2.1]
      simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i e; cases e; exact absurd rfl hb.2.2.1
      · rfl
    have h2 : tailEnd (b :: k ++ 61 :: (q ++ u)) = none := by rw [List.cons_append, tailEnd_other b _ hb.2.1, if_neg hb.2.2.2.1]
    have ih := key_scan q u hq hs (b :: k) (key ++ [a]) (by simp) fun c hc => hl c (List.mem_cons_of_mem _ hc)
    rw [List.cons_append, keyFrom_cons _ _ _ ha.1, h1, h2]
    simp only [ih, List.append_assoc, List.singleton_append]

/-- ` key=value`, quoted, before nothing or a `;`. -/
theorem match_piece (k v u : PStr) (hk : isLegalKey k = true) (h : Stop u) :
    patMatch (32 :: (k ++ 61 :: (quoteT v ++ u))) = some ({ key := some k, val := some (quoteT v) }, u.drop 1) := by
  obtain ⟨hne, hl⟩ := (legal_iff k).1 hk
  rw [patMatch_eq]
  unfold cookieMatch
  have : (32 :: (k ++ 61 :: (quoteT v ++ u))).dropWhile isSp = k ++ 61 :: (quoteT v ++ u) := by
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [List.dropWhile_cons, show isSp 32 = true by decide]
    simp [(legal_facts (hl a (by simp))).2.1]
  rw [this]
  exact key_scan (quoteT v) u (value_quote v u h) (quote_head v u) k [] hne hl

/-! ### The world -/

/-- `m[...]` of a match. -/
def matchV (t : PStr) (i : Int) : V :=
  match patMatch (t.drop i.toNat) with
  | some (c, u) => .cons (.glob "match") (.chain [match c.key with | some k => .str k | none => .none, match c.val with | some v => .str v | none => .none,
      .int (t.length - u.length)])
  | none => .none

/-- What is written down when a pair is set, and when an attribute is set. -/
def setLine (k r c : V) : V := .cons (.glob "set") (.chain [k, r, c])
def attrLine (k a v : V) : V := .cons (.glob "attribute") (.chain [k, a, v])
def note (l : V) : JM St V V := fun s => (.ok .none, { s with log := l :: s.log })

def jarOp (o : Op) (l : List V) : JM St V V :=
  match o, l with
  | .meth "match", [.glob "_CookiePattern", .str t, .int i] => pure (matchV t i)
  | .meth "group", [.cons (.glob "match") (.cons k (.cons v _)), .str n] => pure (if n = cs "key" then k else v)
  | .meth "end", [.cons (.glob "match") (.cons _ (.cons _ (.cons e _))), _] => pure e
  | .meth "value_decode", [.glob "jar", .str v] => pure (.tup (.chain [.str (unquoteT v), .str v]))
  | .meth "_BaseCookie__set", [.glob "jar", k, r, c] => note (setLine k r c)
  | .item, [.glob "jar", k] => pure (.cons (.glob "morsel") k)
  | _, _ => ckOp o l

def jar : XWorld St V := { ck with
  op := jarOp
  call := fun f l => match f, l with
    | .glob "len", [.str t] => pure (.int t.length)
    | .glob "_unquote", [.str t] => pure (.str (unquoteT t))
    | _, _ => ck.call f l
  prim := fun n l => match n, l with
    | "setitem", [.cons (.glob "morsel") k, a, v] => note (attrLine k a v)
    | _, _ => ckPrim n l }

/-- `; `-separated ` key=value` pairs, with `_quote(value)`: what `output(header='', sep=';')` writes for a `SimpleCookie` without attributes. -/
def ownText : List (PStr × PStr) → PStr
  | [] => []
  | [(k, v)] => 32 :: (k ++ 61 :: quoteT v)
  | (k, v) :: l => 32 :: (k ++ 61 :: (quoteT v ++ 59 :: ownText l))

/-- A key that `Morsel.set` takes and that does not begin with `$`. -/
def GoodKey (k : PStr) : Prop := isLegalKey k = true ∧ k.head? ≠ some 36 ∧ lowerT k ∉ reservedNames

/-- `load` of what `output(header='', sep=';')` wrote sets the same keys to the same values, in the same order, with the coded value
`_quote(value)`, and nothing else; the result is None. -/
def LoadOwn : Prop :=
  ∀ (l : List (PStr × PStr)) (s : St) (n : Nat), (∀ p ∈ l, GoodKey p.1) → l.length < n →
    baParseP n jar (.glob "jar", .str (ownText l), .glob "_CookiePattern") s =
      (.ok .none, { s with log := (l.map fun p => setLine (.str p.1) (.str p.2) (.str (quoteT p.2))).reverse ++ s.log })

theorem own_cons (k v : PStr) (l : List (PStr × PStr)) : ∃ u, Stop u ∧ ownText ((k, v) :: l) = 32 :: (k ++ 61 :: (quoteT v ++ u)) ∧ u.drop 1 = ownText l := by
  cases l with
  | nil => exact ⟨[], .inl rfl, by simp [ownText], rfl⟩
  | cons p l => exact ⟨59 :: ownText (p :: l), .inr ⟨_, rfl⟩, rfl, rfl⟩

def lineOf (p : PStr × PStr) : Item V := .pair (.str p.1) (.tup (.chain [.str p.2, .str (quoteT p.2)]))

theorem jar_le (a b : Int) (s : St) : jar.prim "<=" [.int a, .int b] s = (.ok (.bool (decide (a ≤ b))), s) := rfl
theorem jar_lt (a b : Int) (s : St) : jar.prim "<" [.int a, .int b] s = (.ok (.bool (decide (a < b))), s) := rfl
theorem jar_bool (b : Bool) (s : St) : jar.truth (.bool b) s = (.ok b, s) := rfl
theorem jar_match (t : PStr) (i : Int) (s : St) : jar.op (.meth "match") [.glob "_CookiePattern", .str t, .int i] s = (.ok (matchV t i), s) := rfl
theorem jar_key (k v e : V) (s : St) : jar.op (.meth "group") [.cons (.glob "match") (.chain [k, v, e]), .str (cs "key")] s = (.ok k, s) := rfl
theorem jar_val (k v e : V) (s : St) : jar.op (.meth "group") [.cons (.glob "match") (.chain [k, v, e]), .str (cs "val")] s = (.ok v, s) := by
  show ((.ok (if cs "val" = cs "key" then k else v), s) : Out St V V) = _
  rw [if_neg (by decide)]
theorem jar_end (k v e z : V) (s : St) : jar.op (.meth "end") [.cons (.glob "match") (.chain [k, v, e]), z] s = (.ok e, s) := rfl
theorem jar_yes (k : V) (s : St) : jar.truth (.cons (.glob "match") k) s = (.ok true, s) := rfl
theorem jar_head (a : Nat) (w : PStr) (s : St) : jar.op .item [.str (a :: w), .int 0] s = (.ok (.str [a]), s) := rfl
theorem jar_eq (a b : PStr) (s : St) : eqX jar (.str a) (.str b) s = (.ok (decide (a = b)), s) := by
  show ((.ok (decide (V.str a = V.str b)), s) : Out St V Bool) = _
  simp [V.str.injEq]
theorem jar_reserved (k : PStr) (s : St) : lowerIn jar (.str k) "_reserved" s = (.ok (reservedNames.contains (lowerT k)), s) := rfl
theorem jar_decode (v : PStr) (s : St) : jar.op (.meth "value_decode") [.glob "jar", .str v] s = (.ok (.tup (.chain [.str (unquoteT v), .str v])), s) := rfl

theorem in_text (i n : Int) (s : St) : inText jar (.int i) (.int n) s = (.ok (decide (0 ≤ i) && decide (i < n)), s) := by
  have a1 : cmpB jar "<=" (.int 0) (.int i) s = (.ok (decide (0 ≤ i)), s) := by simp only [cmpB, bind_run, jar_le, jar_bool]
  have a2 : cmpB jar "<" (.int i) (.int n) s = (.ok (decide (i < n)), s) := by simp only [cmpB, bind_run, jar_lt, jar_bool]
  show (cmpB jar "<=" (.int 0) (.int i) >>= fun c => if c then cmpB jar "<" (.int i) (.int n) else return false) s = _
  rw [bind_run, a1]
  cases decide (0 ≤ i) with
  | false => rfl
  | true => simpa using a2

theorem pass_own (t : PStr) (i : Nat) (k v : PStr) (l : List (PStr × PStr)) (hk : GoodKey k) (hi : i < t.length) (ht : t.drop i = ownText ((k, v) :: l))
    (items : List (Item V)) (seen : Bool) (s : St) :
    parsePass jar (.glob "jar") (.str t) (.glob "_CookiePattern") (.int t.length) { i := .int i, items, seen } s =
      (.ok (.inl { i := .int (t.length - (ownText l).length), items := items ++ [lineOf (k, v)], seen := true }), s) := by
  obtain ⟨u, hu, e1, e2⟩ := own_cons k v l
  have hm : matchV t i = .cons (.glob "match") (.chain [.str k, .str (quoteT v), .int (t.length - (ownText l).length)]) := by
    unfold matchV
    rw [Int.toNat_natCast, ht, e1, match_piece k v u hk.1 hu, e2]
  obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil ((legal_iff k).1 hk.1).1
  have ha : a ≠ 36 := by rintro rfl; exact hk.2.1 rfl
  have h0 : (decide ((0 : Int) ≤ i) && decide ((i : Int) < t.length)) = true := by simp; omega
  have h1 : decide ([a] = cs "$") = false := by
    have : cs "$" = [36] := rfl
    simp [this, ha]
  have h2 : reservedNames.contains (lowerT (a :: w)) = false := by simpa using hk.2.2
  have e0 : jar.int = V.int := rfl
  have e3 : jar.str = V.str := rfl
  have h3 : jar.isNone (.str (quoteT v)) = false := rfl
  simp only [parsePass, bind_run, in_text, h0, ite_true, jar_match, hm, jar_yes, e0, e3, jar_key, jar_val, jar_end, jar_head, jar_eq, h1, Bool.false_eq_true,
    ite_false, jar_reserved, h2, h3, jar_decode, pure_run, unquote_quote, lineOf]

theorem own_len (k v : PStr) (l : List (PStr × PStr)) : (ownText l).length < (ownText ((k, v) :: l)).length := by
  obtain ⟨u, _, e1, e2⟩ := own_cons k v l
  rw [e1, ← e2]; simp; omega

theorem loop_own (t : PStr) : ∀ (l : List (PStr × PStr)) (i n : Nat) (items : List (Item V)) (seen : Bool) (s : St), (∀ p ∈ l, GoodKey p.1) → l.length < n →
    i ≤ t.length → t.drop i = ownText l →
    whileX (parsePass jar (.glob "jar") (.str t) (.glob "_CookiePattern") (.int t.length)) n { i := .int i, items, seen } s =
      (.ok (some (items ++ l.map lineOf)), s)
  | l, i, 0, _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | [], i, n + 1, items, seen, s, _, _, hi, ht => by
    have : t.length ≤ i := by
      have := congrArg List.length ht
      simp [ownText] at this; omega
    have h0 : (decide ((0 : Int) ≤ i) && decide ((i : Int) < t.length)) = false := by simp; omega
    simp only [whileX, bind_run, parsePass, in_text, h0, Bool.false_eq_true, ite_false, pure_run, List.map_nil, List.append_nil]
  | (k, v) :: l, i, n + 1, items, seen, s, hl, hn, hi, ht => by
    have hlen := own_len k v l
    have h1 := congrArg List.length ht
    rw [List.length_drop] at h1
    have hlt : i < t.length := by omega
    obtain ⟨u, hu, e1, e2⟩ := own_cons k v l
    have hdrop : t.drop (t.length - (ownText l).length) = ownText l := by
      -- what is left after the pair is an end of the text
      have h2 : ownText l <:+ t := by
        have a1 : ownText l <:+ ownText ((k, v) :: l) := by
          rw [e1, ← e2]
          exact ((List.drop_suffix 1 u).trans (List.suffix_append _ _)).trans ((List.suffix_cons _ _).trans ((List.suffix_append _ _).trans (List.suffix_cons _ _)))
        rw [← ht] at a1
        exact a1.trans (List.drop_suffix _ _)
      exact List.suffix_iff_eq_drop.1 h2 |>.symm
    have hc : ((t.length : Int) - (ownText l).length) = ((t.length - (ownText l).length : Nat) : Int) := by omega
    have ih := loop_own t l (t.length - (ownText l).length) n (items ++ [lineOf (k, v)]) true s (fun p hp => hl p (List.mem_cons_of_mem _ hp))
      (by simpa using hn) (Nat.sub_le _ _) hdrop
    have hp := pass_own t i k v l (hl (k, v) (by simp)) hlt ht items seen s
    rw [hc] at hp
    simp only [whileX, bind_run]
    rw [hp]
    simp only [ih, List.map_cons, List.append_assoc, List.singleton_append]

theorem apply_own : ∀ (l : List (PStr × PStr)) (m : V) (s : St), applyItems jar (.glob "jar") (l.map lineOf) m s =
    (.ok .none, { s with log := (l.map fun p => setLine (.str p.1) (.str p.2) (.str (quoteT p.2))).reverse ++ s.log })
  | [], m, s => rfl
  | (k, v) :: l, m, s => by
    have q1 (s : St) : jar.unpack2 (.tup (.chain [.str v, .str (quoteT v)])) s = (.ok (.str v, .str (quoteT v)), s) := rfl
    have q2 (s : St) : jar.op (.meth "_BaseCookie__set") [.glob "jar", .str k, .str v, .str (quoteT v)] s =
      (.ok .none, { s with log := setLine (.str k) (.str v) (.str (quoteT v)) :: s.log }) := rfl
    have q3 (s : St) : jar.op .item [.glob "jar", .str k] s = (.ok (.cons (.glob "morsel") (.str k)), s) := rfl
    simp only [List.map_cons, lineOf, applyItems, bind_run, q1, q2, q3]
    refine (apply_own l _ _).trans ?_
    simp

theorem loadOwn_proven : LoadOwn := by
  intro l s n hl hn
  have q (t : PStr) : g jar "len" [.str t] s = (.ok (.int t.length), s) := rfl
  have h := loop_own (ownText l) l 0 n [] false s hl hn (Nat.zero_le _) rfl
  have e0 : jar.int 0 = .int ((0 : Nat) : Int) := rfl
  simp only [baParseP, bind_run, q, e0, h, List.nil_append]
  exact apply_own l _ s

end PyLean.TextLibs.Ck
