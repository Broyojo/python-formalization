import PyLean.CoreLibs.ValMod.Hoare
import PyLean.CoreLibs.ValMod.Request
import PyLean.CoreLibs.NetMod.CjWords

/-! `split_header_words`, `join_header_words`, Lib/http/cookiejar.py:349-459, on actual texts -/

namespace PyLean.CoreLibs.ValMod.Wo

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-! ### The regular expressions -/

/-- `[^=\s;,]` -/
def isTok (c : Nat) : Bool := !(isSpace c || c == 61 || c == 59 || c == 44)
/-- `[^\s;,]` -/
def isVal (c : Nat) : Bool := !(isSpace c || c == 59 || c == 44)
/-- `[=\s;]` -/
def isJunk (c : Nat) : Bool := isSpace c || c == 61 || c == 59
/-- `HEADER_TOKEN_RE`: the group and what follows the match -/
def tokM (t : T) : Option (T × T) := let u := t.dropWhile isSpace; if u.takeWhile isTok = [] then none else some (u.takeWhile isTok, u.dropWhile isTok)
/-- `^\s*=\s*` -/
def eqM (t : T) : Option T := match t.dropWhile isSpace with | 61 :: r => some (r.dropWhile isSpace) | _ => none
/-- `([^"\\]*(?:\\.[^"\\]*)*)"`: the group and what follows the quote -/
def quoted : T → Option (T × T)
  | [] => none
  | 34 :: r => some ([], r)
  | [92] => none
  | 92 :: c :: r => if c = 10 then none else (quoted r).map fun p => (92 :: c :: p.1, p.2)
  | c :: r => (quoted r).map fun p => (c :: p.1, p.2)
def quoM (t : T) : Option (T × T) := match eqM t with | some (34 :: r) => quoted r | _ => none
def valM (t : T) : Option (T × T) := (eqM t).map fun u => (u.takeWhile isVal, u.dropWhile isVal)
/-- `HEADER_ESCAPE_RE.sub(r"\1", t)`: a backslash and any character but a line end is that character -/
def unesc : T → T
  | [] => []
  | [c] => [c]
  | 92 :: c :: r => if c = 10 then 92 :: 10 :: unesc r else c :: unesc r
  | c :: d :: r => c :: unesc (d :: r)

/-! ### The world: the texts that are left, the list that is given back and the list `pairs` -/

structure Sh where
  todo : List V := []
  out : Option (List V) := none
  /-- None after `result.append(pairs)`: a later step on the same `pairs` is then not known, as `result` holds it. -/
  cur : Option (List V) := none
abbrev MSh := M Sh V V
def matV (t : T) : Option (T × T) → V | some (g, r) => .mat t 0 (t.length - r.length) [.str g] | none => .none
def shT (n : String) (a : List V) : Option MSh := match n, a with
  | "[]", [] => some fun s => match s.out with | none => (.ok (.name "result"), { s with out := some [] }) | some _ => (.ok (.name "pairs"), { s with cur := some [] })
  | "iter(_)", [.lst l] => some fun s => (.ok (.name "texts"), { s with todo := l })
  | "HEADER_TOKEN_RE.search(_)", [.str t] => some (pure (matV t (tokM t)))
  | "HEADER_QUOTED_VALUE_RE.search(_)", [.str t] => some (pure (matV t (quoM t)))
  | "HEADER_VALUE_RE.search(_)", [.str t] => some (pure (matV t (valM t)))
  | "HEADER_ESCAPE_RE.sub(_, _)", [.str _, .str t] => some (pure (.str (unesc t)))
  | "unmatched(_)", [.mat t i j _] => some (pure (.str (t.take i ++ t.drop j)))
  | "_.group(_)", [.mat _ _ _ [g], .int 1] => some (pure g)
  | "_.append(_)", [.name "pairs", v] => some fun s => match s.cur with | some l => (.ok .none, { s with cur := some (l ++ [v]) }) | none => unmodelled s
  | "_.append(_)", [.name "result", .name "pairs"] => some fun s => match s.out, s.cur with | some o, some l => (.ok .none, { s with out := some (o ++ [.lst l]), cur := none }) | _, _ => unmodelled s
  | "re.subn(_, _, _)", [.str _, .str _, .str t] => some (pure (.tup [.str (t.dropWhile isJunk), .int 1]))
  | _, _ => none
def shTest (n : String) (a : List V) : Option Bool := match n, a with
  | "isinstance(_, str)", [.str _] => some true
  | "isinstance(_, str)", [.lst _] => some false
  | _, _ => none
def Wsh : World Sh V := { vW (also shT txt) (alsoT shTest cmps) with
  truth := fun v s => match v with | .name "pairs" => (match s.cur with | some l => (.ok !l.isEmpty, s) | none => unmodelled s) | v => (.ok (truthV v), s)
  next := fun _ s => match s.todo with | x :: r => (.ok (some x), { s with todo := r }) | [] => (.ok none, s) }
table shTest
table matV
section
variable (t u : T) (l o : List V) (c : Option (List V)) (q : Option (List V)) (v : V) (i j : Nat)
@[vrun ↓] theorem sh_new0 : Wsh.call "[]" [] ⟨l, none, c⟩ = (.ok (.name "result"), ⟨l, some [], c⟩) := rfl
@[vrun ↓] theorem sh_new : Wsh.call "[]" [] ⟨l, some o, c⟩ = (.ok (.name "pairs"), ⟨l, some o, some []⟩) := rfl
@[vrun ↓] theorem sh_app (p : List V) : Wsh.call "_.append(_)" [.name "pairs", v] ⟨l, q, some p⟩ = (.ok .none, ⟨l, q, some (p ++ [v])⟩) := rfl
@[vrun ↓] theorem sh_res (p : List V) : Wsh.call "_.append(_)" [.name "result", .name "pairs"] ⟨l, some o, some p⟩ = (.ok .none, ⟨l, some (o ++ [.lst p]), none⟩) := rfl
@[vrun] theorem sh_tok : Wsh.call "HEADER_TOKEN_RE.search(_)" [.str t] = pure (matV t (tokM t)) := rfl
@[vrun] theorem sh_quo : Wsh.call "HEADER_QUOTED_VALUE_RE.search(_)" [.str t] = pure (matV t (quoM t)) := rfl
@[vrun] theorem sh_val : Wsh.call "HEADER_VALUE_RE.search(_)" [.str t] = pure (matV t (valM t)) := rfl
@[vrun] theorem sh_esc : Wsh.call "HEADER_ESCAPE_RE.sub(_, _)" [.str u, .str t] = pure (.str (unesc t)) := rfl
@[vrun] theorem sh_unm (g : List V) : Wsh.call "unmatched(_)" [.mat t i j g] = pure (.str (t.take i ++ t.drop j)) := rfl
@[vrun] theorem sh_group (g : V) : Wsh.call "_.group(_)" [.mat t i j [g], .int 1] = pure g := rfl
@[vrun] theorem sh_subn (u' : T) : Wsh.call "re.subn(_, _, _)" [.str u', .str u, .str t] = pure (.tup [.str (t.dropWhile isJunk), .int 1]) := rfl
@[vrun] theorem sh_lstrip : Wsh.call "_.lstrip()" [.str t] = pure (.str (lstrip t)) := rfl
@[vrun] theorem sh_rstrip : Wsh.call "_.rstrip()" [.str t] = pure (.str (rstrip t)) := rfl
@[vrun] theorem sh_starts : Wsh.call "_.startswith(_)" [.str t, .str u] = pure (.bool (u.isPrefixOf t)) := rfl
@[vrun] theorem sh_from (i : Int) : Wsh.call "_[_:]" [.str t, .int i] = pure (.str (t.drop (bound t.length i))) := rfl
end
@[vrun] theorem sh_test (n : String) (a : List V) : Wsh.test n a = match alsoT shTest cmps n a with | some b => pure b | none => unmodelled := rfl
@[vrun ↓] theorem sh_pairs (l p : List V) (o : Option (List V)) : Wsh.truth (.name "pairs") ⟨l, o, some p⟩ = (.ok !p.isEmpty, ⟨l, o, some p⟩) := rfl
@[vrun] theorem sh_none' : Wsh.truth .none = pure false := rfl
@[vrun] theorem sh_str' (t : T) : Wsh.truth (.str t) = pure !t.isEmpty := rfl
@[vrun] theorem sh_bool' (t : Bool) : Wsh.truth (.bool t) = pure t := rfl
@[vrun] theorem sh_mat' (t : T) (i j : Nat) (g : List V) : Wsh.truth (.mat t i j g) = pure true := rfl
@[vrun] theorem sh_none : Wsh.none = .none := rfl
@[vrun] theorem sh_s (n : String) : World.s Wsh n = .str (cs n) := rfl
@[vrun] theorem sh_int (n : Int) : Wsh.int n = .int n := rfl
@[vrun] theorem sh_tup (n : List V) : Wsh.tup n = .tup n := rfl
@[vrun] theorem sh_items (v : V) : Wsh.items v = itemsV v := rfl

/-! ### What the words of a header are -/

/-- A quoted text and what it means -/
inductive Quo : T → T → Prop
  | nil : Quo [] []
  | char {c : Nat} {q v : T} (h1 : c ≠ 34) (h2 : c ≠ 92) (h : Quo q v) : Quo (c :: q) (c :: v)
  | esc {c : Nat} {q v : T} (h1 : c ≠ 10) (h : Quo q v) : Quo (92 :: c :: q) (c :: v)
/-- White space, `=`, white space, and then no white space -/
def Eq1 (e r : T) : Prop := ∃ a b : T, e = a ++ 61 :: b ∧ (∀ c ∈ a, isSpace c = true) ∧ (∀ c ∈ b, isSpace c = true) ∧ ∀ c, r.head? = some c → isSpace c = false
/-- What stands after a name `(p, value, rest)`: `= "..."`, `= text`, or nothing of the kind -/
inductive Val : T → Option T → T → Prop
  | quoted {e q v r : T} (h : Eq1 e (34 :: (q ++ 34 :: r))) (h2 : Quo q v) : Val (e ++ 34 :: (q ++ 34 :: r)) (some v) r
  | plain {e v r : T} (h : Eq1 e (v ++ r)) (h2 : ∀ c ∈ v, isVal c = true) (h3 : ∀ c, r.head? = some c → isVal c = false) (h4 : ∀ q w s, v ++ r = 34 :: (q ++ 34 :: s) → ¬Quo q w) : Val (e ++ (v ++ r)) (some v) r
  | lone {r : T} (h : ∀ e s, r = e ++ s → ¬Eq1 e s) : Val r none r
inductive Item where
  | pair (n : T) (v : Option T)
  | comma
  | junk
/-- `t` begins with the item, and the rest follows. -/
inductive First : T → Item → T → Prop
  | pair {a n u r : T} {v : Option T} (h1 : ∀ c ∈ a, isSpace c = true) (h2 : n ≠ []) (h3 : ∀ c ∈ n, isTok c = true) (h4 : ∀ c, u.head? = some c → isTok c = false) (h5 : Val u v r) : First (a ++ (n ++ u)) (.pair n v) r
  | comma {a r : T} (h1 : ∀ c ∈ a, isSpace c = true) : First (a ++ 44 :: r) .comma r
  | junk {j r : T} (h1 : j ≠ []) (h2 : ∀ c ∈ j, isJunk c = true) (h3 : ∀ c, r.head? = some c → isJunk c = false) (h4 : 61 ∈ j ∨ 59 ∈ j ∨ r = []) : First (j ++ r) .junk r
/-- The items of a text, from the left -/
inductive Reads : T → List Item → Prop
  | nil : Reads [] []
  | cons {t r : T} {i : Item} {l : List Item} (h1 : t ≠ []) (h : First t i r) (h2 : Reads r l) : Reads t (i :: l)
def Item.pair? : Item → Option (T × Option T) | .pair n v => some (n, v) | _ => none
/-- The pairs between the commas; where there is none, no list -/
def bunch : List Item → List (T × Option T) → List (List (T × Option T))
  | [], cur => if cur = [] then [] else [cur]
  | .comma :: l, cur => if cur = [] then bunch l [] else cur :: bunch l []
  | .pair n v :: l, cur => bunch l (cur ++ [(n, v)])
  | .junk :: l, cur => bunch l cur

/-! ### The first item by the expressions -/

theorem dropW_split (p : Nat → Bool) (a u : T) (h1 : ∀ c ∈ a, p c = true) (h2 : ∀ c, u.head? = some c → p c = false) : (a ++ u).dropWhile p = u ∧ (a ++ u).takeWhile p = a := by
  induction a with
  | nil => cases u with
    | nil => exact ⟨rfl, rfl⟩
    | cons c u => simp [h2 c rfl]
  | cons c a ih => have := ih (fun c hc => h1 c (by simp [hc])); simp [h1 c (by simp), this]
theorem dropW_head (p : Nat → Bool) (t : T) : ∀ c, (t.dropWhile p).head? = some c → p c = false := by
  intro c h
  induction t with
  | nil => simp at h
  | cons d t ih =>
    by_cases hd : p d = true
    · rw [List.dropWhile_cons, ite_eq_left hd] at h; exact ih h
    · rw [List.dropWhile_cons, ite_eq_right hd] at h; simp at h; subst h; simpa using hd
theorem takeW_all (p : Nat → Bool) (t : T) : ∀ c ∈ t.takeWhile p, p c = true := by
  intro c h
  induction t with
  | nil => simp at h
  | cons d t ih =>
    by_cases hd : p d = true
    · rw [List.takeWhile_cons, ite_eq_left hd] at h; exact (List.mem_cons.1 h).elim (fun e => e ▸ hd) ih
    · rw [List.takeWhile_cons, ite_eq_right hd] at h; simp at h
theorem quoted_of {q v : T} (h : Quo q v) (r : T) : quoted (q ++ 34 :: r) = some (q, r) ∧ unesc q = v := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @char c q v h1 h2 h ih =>
    constructor
    · rw [List.cons_append]; unfold quoted; split
      · simp_all
      · simp_all
      · simp_all
      · simp_all
      · rename_i e; injection e with e1 e2; subst e1 e2; rw [ih.1]; rfl
    · cases q with
      | nil => cases h; rfl
      | cons d q => unfold unesc; split <;> simp_all
  | @esc c q v h1 h ih =>
    constructor
    · show quoted (92 :: c :: (q ++ 34 :: r)) = _
      rw [quoted, ite_eq_right h1, ih.1]; rfl
    · rw [unesc, ite_eq_right h1, ih.2]
theorem quoted_some : ∀ (t q r : T), quoted t = some (q, r) → t = q ++ 34 :: r ∧ Quo q (unesc q) := by
  intro t
  induction t using quoted.induct with
  | case1 => intro q r h; simp [quoted] at h
  | case2 r0 => intro q r h; simp [quoted] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, .nil⟩
  | case3 => intro q r h; simp [quoted] at h
  | case4 r0 => intro q r h; simp [quoted] at h
  | case5 c r0 hc ih =>
    intro q r h
    rw [quoted, ite_eq_right hc] at h
    cases hq : quoted r0 with
    | none => rw [hq] at h; cases h
    | some p => rw [hq] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); obtain ⟨h1, h2⟩ := ih _ _ hq; refine ⟨by rw [h1]; simp, ?_⟩; rw [unesc, ite_eq_right hc]; exact .esc hc h2
  | case6 c r0 h1 h2 h3 ih =>
    intro q r h
    have hc : c ≠ 92 := by
      intro e; subst e
      cases r0 with
      | nil => exact h2 rfl rfl
      | cons d r0 => exact h3 d r0 rfl rfl
    have h34 : c ≠ 34 := fun e => h1 e
    have he : quoted (c :: r0) = (quoted r0).map fun p => (c :: p.1, p.2) := by
      conv => lhs; unfold quoted
      split <;> simp_all
    rw [he] at h
    cases hq : quoted r0 with
    | none => rw [hq] at h; cases h
    | some p =>
      rw [hq] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); obtain ⟨h4, h5⟩ := ih _ _ hq
      have hu : unesc (c :: p.1) = c :: unesc p.1 := by
        cases p.1 with
        | nil => rfl
        | cons d q => conv => lhs; unfold unesc
                      split <;> simp_all
      refine ⟨by rw [h4]; simp, ?_⟩; rw [hu]; exact .char h34 hc h5
theorem eqM_of {e r : T} (h : Eq1 e r) : eqM (e ++ r) = some r := by
  obtain ⟨a, b, rfl, h1, h2, h3⟩ := h
  unfold eqM
  rw [List.append_assoc, (dropW_split isSpace a _ h1 (by intro c hc; simp at hc; subst hc; decide)).1]
  show some ((b ++ r).dropWhile isSpace) = _
  rw [(dropW_split isSpace b r h2 h3).1]
theorem eqM_some {t r : T} (h : eqM t = some r) : ∃ e, t = e ++ r ∧ Eq1 e r := by
  unfold eqM at h
  split at h
  · rename_i r0 hd
    injection h with h; subst h
    refine ⟨t.takeWhile isSpace ++ 61 :: r0.takeWhile isSpace, ?_, _, _, rfl, takeW_all _ _, takeW_all _ _, dropW_head _ _⟩
    rw [List.append_assoc, List.cons_append, List.takeWhile_append_dropWhile, ← hd, List.takeWhile_append_dropWhile]
  · cases h
/-- The value after a name and the rest, by the two expressions -/
def valOf (u : T) : Option T × T := match quoM u with | some (q, r) => (some (unesc q), r) | none => match valM u with | some (v, r) => (some v, r) | none => (none, u)
theorem valOf_of {u r : T} {v : Option T} (h : Val u v r) : valOf u = (v, r) := by
  unfold valOf
  cases h with
  | @quoted e q v r h h2 =>
    have h3 : quoM (e ++ 34 :: (q ++ 34 :: r)) = some (q, r) := by unfold quoM; rw [eqM_of h]; exact (quoted_of h2 r).1
    rw [h3]; dsimp only; rw [(quoted_of h2 r).2]
  | @plain e v r h h2 h3 h4 =>
    have h5 : quoM (e ++ (v ++ r)) = none := by
      unfold quoM; rw [eqM_of h]
      cases hv : v ++ r with
      | nil => rfl
      | cons c w =>
        by_cases hc : c = 34
        · subst hc
          show quoted w = none
          cases hq : quoted w with
          | none => rfl
          | some p => obtain ⟨h6, h7⟩ := quoted_some w p.1 p.2 hq; exact absurd h7 (h4 _ _ p.2 (by rw [hv, h6]))
        · split
          · rename_i e1; injection e1 with e1; injection e1 with e1; exact absurd e1 hc
          · rfl
    have h6 : valM (e ++ (v ++ r)) = some (v, r) := by unfold valM; rw [eqM_of h, Option.map_some, (dropW_split isVal v r h2 h3).1, (dropW_split isVal v r h2 h3).2]
    rw [h5, h6]
  | lone h =>
    have h1 : eqM u = none := by
      cases he : eqM u with
      | none => rfl
      | some s => obtain ⟨e, h2, h3⟩ := eqM_some he; exact absurd h3 (h e s h2)
    have h2 : quoM u = none := by unfold quoM; rw [h1]
    have h3 : valM u = none := by unfold valM; rw [h1]; rfl
    rw [h2, h3]
theorem valOf_is (u : T) : Val u (valOf u).1 (valOf u).2 := by
  unfold valOf
  cases hq : quoM u with
  | some p =>
    unfold quoM at hq
    split at hq
    · rename_i r he
      obtain ⟨e, h1, h2⟩ := eqM_some he
      obtain ⟨h3, h4⟩ := quoted_some r p.1 p.2 hq
      subst h3; rw [h1]; exact .quoted h2 h4
    · cases hq
  | none =>
    dsimp only
    cases he : eqM u with
    | none =>
      have : valM u = none := by unfold valM; rw [he]; rfl
      rw [this]; exact .lone fun e s h1 h2 => by rw [h1, eqM_of h2] at he; cases he
    | some s =>
      have hv : valM u = some (s.takeWhile isVal, s.dropWhile isVal) := by unfold valM; rw [he]; rfl
      rw [hv]; dsimp only
      obtain ⟨e, h1, h2⟩ := eqM_some he
      have h3 : u = e ++ (s.takeWhile isVal ++ s.dropWhile isVal) := by rw [List.takeWhile_append_dropWhile]; exact h1
      have key : Val (e ++ (s.takeWhile isVal ++ s.dropWhile isVal)) (some (s.takeWhile isVal)) (s.dropWhile isVal) := by
        refine .plain (by rw [List.takeWhile_append_dropWhile]; exact h2) (takeW_all _ _) (dropW_head _ _) fun q w r h4 h5 => ?_
        rw [List.takeWhile_append_dropWhile] at h4
        unfold quoM at hq
        rw [he, h4] at hq
        have hq : quoted (q ++ 34 :: r) = none := hq
        rw [(quoted_of h5 r).1] at hq; cases hq
      rw [← h3] at key; exact key
/-- The first item and the rest, in the order in which the body asks -/
def next (t : T) : Item × T := match tokM t with
  | some (n, u) => (.pair n (valOf u).1, (valOf u).2)
  | none => if (t.dropWhile isSpace).head? = some 44 then (.comma, (t.dropWhile isSpace).tail) else (.junk, t.dropWhile isJunk)
theorem tok_facts {c : Nat} (h : isTok c = true) : isSpace c = false ∧ c ≠ 61 ∧ c ≠ 59 ∧ c ≠ 44 := by simpa [isTok, and_assoc] using h
theorem next_of {t r : T} {i : Item} (h : First t i r) : next t = (i, r) := by
  unfold next
  cases h with
  | @pair a n u r v h1 h2 h3 h4 h5 =>
    have e : tokM (a ++ (n ++ u)) = some (n, u) := by
      unfold tokM
      rw [(dropW_split isSpace a (n ++ u) h1 (by intro c hc; cases n with | nil => exact absurd rfl h2 | cons d n => simp at hc; subst hc; exact (tok_facts (h3 _ (by simp))).1)).1]
      dsimp only
      rw [(dropW_split isTok n u h3 h4).1, (dropW_split isTok n u h3 h4).2, ite_eq_right h2]
    rw [e]; dsimp only; rw [valOf_of h5]
  | @comma a r h1 =>
    have hd := (dropW_split isSpace a (44 :: r) h1 (by intro c hc; simp at hc; subst hc; decide)).1
    have e : tokM (a ++ 44 :: r) = none := by unfold tokM; rw [hd]; rfl
    rw [e]; dsimp only; rw [hd]; rfl
  | @junk j r h1 h2 h3 h4 =>
    have key : ∀ j : T, (∀ c ∈ j, isJunk c = true) → (61 ∈ j ∨ 59 ∈ j ∨ r = []) → ((j ++ r).dropWhile isSpace).head? = none ∨ ((j ++ r).dropWhile isSpace).head? = some 61 ∨ ((j ++ r).dropWhile isSpace).head? = some 59 := by
      intro j hj h4
      induction j with
      | nil => rcases h4 with h | h | h <;> first | simp at h | (subst h; exact .inl rfl)
      | cons c j ih =>
        by_cases hc : isSpace c = true
        · rw [List.cons_append, List.dropWhile_cons, ite_eq_left hc]
          have n1 : c ≠ 61 := by rintro rfl; revert hc; decide
          have n2 : c ≠ 59 := by rintro rfl; revert hc; decide
          refine ih (fun c hc => hj c (by simp [hc])) ?_
          rcases h4 with h | h | h
          · exact .inl (by simpa [n1.symm] using h)
          · exact .inr (.inl (by simpa [n2.symm] using h))
          · exact .inr (.inr h)
        · rw [List.cons_append, List.dropWhile_cons, ite_eq_right hc]
          have := hj c (by simp)
          simp [isJunk, hc] at this
          rcases this with rfl | rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr rfl)
    have hk := key j h2 h4
    have e : tokM (j ++ r) = none := by
      unfold tokM; dsimp only
      cases hd : (j ++ r).dropWhile isSpace with
      | nil => rfl
      | cons c w =>
        have : isTok c = false := by rw [hd] at hk; simp at hk; rcases hk with rfl | rfl <;> decide
        rw [List.takeWhile_cons, this]; rfl
    rw [e]; dsimp only
    rw [ite_eq_right (by intro h; rw [h] at hk; simp at hk), (dropW_split isJunk j r h2 h3).1]
theorem next_is (t : T) (ht : t ≠ []) : First t (next t).1 (next t).2 := by
  unfold next
  have hs : t.takeWhile isSpace ++ t.dropWhile isSpace = t := List.takeWhile_append_dropWhile ..
  cases h : tokM t with
  | some p =>
    unfold tokM at h; dsimp only at h
    split at h
    · cases h
    · rename_i hn
      injection h with h; subst h; dsimp only
      have key := First.pair (takeW_all isSpace t) hn (takeW_all _ _) (dropW_head isTok (t.dropWhile isSpace)) (valOf_is _)
      rw [List.takeWhile_append_dropWhile, hs] at key; exact key
  | none =>
    unfold tokM at h; dsimp only at h
    split at h
    · rename_i hn
      dsimp only
      split
      · rename_i hc
        cases hd : t.dropWhile isSpace with
        | nil => rw [hd] at hc; simp at hc
        | cons c r =>
          rw [hd] at hc hs; simp at hc; subst hc
          have key := First.comma (r := r) (takeW_all isSpace t); rw [hs] at key; exact key
      · rename_i hc
        have hj : t.takeWhile isJunk ++ t.dropWhile isJunk = t := List.takeWhile_append_dropWhile ..
        cases hd : t.dropWhile isSpace with
        | nil =>
          have h1 : ∀ c ∈ t, isJunk c = true := by
            intro c hc; rw [hd, List.append_nil] at hs; rw [← hs] at hc
            simp [isJunk, takeW_all _ _ c hc]
          obtain ⟨a1, a2⟩ := dropW_split isJunk t [] h1 (by simp)
          rw [List.append_nil] at a1 a2
          have key := First.junk (r := []) ht h1 (by simp) (.inr (.inr rfl))
          rw [a1]; rw [List.append_nil] at key; exact key
        | cons c r =>
          rw [hd] at hn hc hs
          have h1 : isSpace c = false := dropW_head isSpace t c (by rw [hd]; rfl)
          have h2 : isTok c = false := by
            cases hx : isTok c with
            | false => rfl
            | true => rw [List.takeWhile_cons, hx] at hn; simp at hn
          have h3 : c = 61 ∨ c = 59 := by
            by_cases a1 : c = 61
            · exact .inl a1
            · by_cases a2 : c = 59
              · exact .inr a2
              · simp [isTok, h1, a1, a2] at h2; exact absurd (by rw [h2]; rfl) hc
          have h4 : c ∈ t.takeWhile isJunk := by
            have hx : ∀ a : T, (∀ d ∈ a, isSpace d = true) → c ∈ (a ++ c :: r).takeWhile isJunk := by
              intro a
              induction a with
              | nil => intro _; rw [List.nil_append, List.takeWhile_cons, ite_eq_left (by rcases h3 with rfl | rfl <;> decide)]; simp
              | cons d a ih => intro ha; rw [List.cons_append, List.takeWhile_cons, ite_eq_left (by simp [isJunk, ha d (by simp)])]; exact List.mem_cons_of_mem _ (ih fun d hd => ha d (by simp [hd]))
            have := hx _ (takeW_all isSpace t); rw [hs] at this; exact this
          have key := First.junk (j := t.takeWhile isJunk) (r := t.dropWhile isJunk) (by intro e; rw [e] at h4; simp at h4) (takeW_all _ _) (dropW_head _ _) (by rcases h3 with rfl | rfl <;> simp [h4])
          rw [hj] at key; exact key
    · cases h
theorem first_len {t r : T} {i : Item} (h : First t i r) : r.length < t.length ∧ ∃ p, t = p ++ r := by
  have hv : ∀ {u r : T} {v : Option T}, Val u v r → r.length ≤ u.length ∧ ∃ p, u = p ++ r := by
    intro u r v h
    cases h with
    | @quoted e q v r h h2 => exact ⟨by simp; omega, e ++ 34 :: (q ++ [34]), by simp⟩
    | @plain e v r h h2 h3 h4 => exact ⟨by simp; omega, e ++ v, by simp⟩
    | lone h => exact ⟨Nat.le_refl _, [], rfl⟩
  cases h with
  | @pair a n u r v h1 h2 h3 h4 h5 =>
    obtain ⟨x, p, y⟩ := hv h5
    have := List.length_pos_iff.2 h2
    exact ⟨by simp; omega, a ++ (n ++ p), by rw [y]; simp⟩
  | @comma a r h1 => exact ⟨by simp; omega, a ++ [44], by simp⟩
  | @junk j r h1 h2 h3 h4 => have := List.length_pos_iff.2 h1; exact ⟨by simp; omega, j, rfl⟩
theorem reads_ex : ∀ (n : Nat) (t : T), t.length < n → ∃ l, Reads t l := by
  intro n
  induction n with
  | zero => intro t h; omega
  | succ n ih =>
    intro t h
    by_cases ht : t = []
    · subst ht; exact ⟨[], .nil⟩
    · have h1 := next_is t ht
      obtain ⟨l, h2⟩ := ih _ (Nat.lt_of_lt_of_le (first_len h1).1 (by omega))
      exact ⟨_, .cons ht h1 h2⟩
theorem reads_one {t : T} {l l' : List Item} (h : Reads t l) (h' : Reads t l') : l = l' := by
  induction h generalizing l' with
  | nil => cases h' with | nil => rfl | cons h1 => exact absurd rfl h1
  | cons h1 h h2 ih =>
    cases h' with
    | nil => exact absurd rfl h1
    | cons h3 h4 h5 =>
      have := (next_of h).symm.trans (next_of h4)
      injection this with e1 e2; subst e1 e2
      rw [ih h5]
/-! ### The body of split_header_words -/

theorem mat_rest {p r : T} (g : T) : (p ++ r).take 0 ++ (p ++ r).drop ((p ++ r).length - r.length) = r := by simp
theorem tokM_ex {t n u : T} (h : tokM t = some (n, u)) : ∃ p, t = p ++ u := by
  unfold tokM at h; dsimp only at h; split at h
  · cases h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨t.takeWhile isSpace ++ (t.dropWhile isSpace).takeWhile isTok, by rw [List.append_assoc, List.takeWhile_append_dropWhile, List.takeWhile_append_dropWhile]⟩
theorem quoM_ex {t n u : T} (h : quoM t = some (n, u)) : ∃ p, t = p ++ u := by
  unfold quoM at h; split at h
  · rename_i r he; obtain ⟨e, h1, _⟩ := eqM_some he; obtain ⟨h3, _⟩ := quoted_some _ _ _ h; exact ⟨e ++ 34 :: (n ++ [34]), by rw [h1, h3]; simp⟩
  · cases h
theorem valM_ex {t n u : T} (h : valM t = some (n, u)) : (∃ p, t = p ++ u) ∧ rstrip n = n := by
  unfold valM at h
  cases he : eqM t with
  | none => rw [he] at h; cases h
  | some s =>
    rw [he] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨e, h1, _⟩ := eqM_some he
    refine ⟨⟨e ++ s.takeWhile isVal, by rw [List.append_assoc, List.takeWhile_append_dropWhile]; exact h1⟩, ?_⟩
    unfold rstrip
    have h2 : ∀ c ∈ (s.takeWhile isVal).reverse, isSpace c = false := fun c hc => by
      have := takeW_all isVal s c (by simpa using hc); simp [isVal, and_assoc] at this; exact this.1
    have : (s.takeWhile isVal).reverse.dropWhile isSpace = (s.takeWhile isVal).reverse := by
      cases hr : (s.takeWhile isVal).reverse with
      | nil => rfl
      | cons c l => rw [List.dropWhile_cons, h2 c (by rw [hr]; simp)]; rfl
    rw [this, List.reverse_reverse]
def pV (p : T × Option T) : V := .tup [.str p.1, match p.2 with | some v => .str v | none => .none]
def lV (l : List (T × Option T)) : V := .lst (l.map pV)
theorem bunch_cons (i : Item) (l : List Item) (cur : List (T × Option T)) : bunch (i :: l) cur = (match i with | .comma => if cur = [] then [] else [cur] | _ => []) ++ bunch l (match i with | .comma => [] | .pair n v => cur ++ [(n, v)] | .junk => cur) := by
  cases i <;> simp only [bunch, List.nil_append]
  split <;> simp_all
theorem isE (t : T) : (!t.isEmpty) = decide (t ≠ []) := by cases t <;> simp
theorem isEL (t : List (T × Option T)) : (!(t.map pV).isEmpty) = decide (t ≠ []) := by cases t <;> simp
theorem lsp (t : T) : (cs ",").isPrefixOf (lstrip t) = decide ((t.dropWhile isSpace).head? = some 44) := by
  unfold lstrip
  cases t.dropWhile isSpace with
  | nil => rfl
  | cons c l => show (44 == c && _) = _; simp [cs]; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; exact eq_comm
abbrev V7 := V × V × V × V × V × V × V
theorem split_v (n : Nat) (xs : List (T × List Item)) (hx : ∀ x ∈ xs, Reads x.1 x.2) (hn : xs.length < n) (hl : ∀ x ∈ xs, x.1.length < n) :
    ∃ s', splitHeaderWords Wsh n (.lst (xs.map fun x => .str x.1)) ⟨[], none, none⟩ = (.ok (.name "result"), s') ∧ s'.out = some ((xs.flatMap fun x => bunch x.2 []).map lV) := by
  unfold splitHeaderWords
  run []
  generalize hR : overE Wsh n _ _ _ _ _ = R
  have key : R.1 = .ok () ∧ R.2.out = some ((xs.flatMap fun x => bunch x.2 []).map lV) := by
    rw [← hR]
    refine for_rel (G := Option (List V) × Option (List V)) Wsh (.lst (xs.map fun x => .str x.1)) (.name "texts") ⟨[], some [], none⟩ (fun l g => ⟨l, g.1, g.2⟩) (xs.map fun x => .str x.1) (some [], none) rfl (fun _ _ _ => rfl) (fun _ => rfl) _ _
      (fun l _ g => ∃ (ys : List (T × List Item)) (o : List (List (T × Option T))), l = ys.map (fun x => .str x.1) ∧ (∀ x ∈ ys, Reads x.1 x.2 ∧ x.1.length < n) ∧ g.1 = some (o.map lV) ∧ o ++ (ys.flatMap fun x => bunch x.2 []) = xs.flatMap fun x => bunch x.2 [])
      (fun r s => r = .ok () ∧ s.out = some ((xs.flatMap fun x => bunch x.2 []).map lV)) ?_ ?_ n (by simpa using hn) () ⟨xs, [], rfl, fun x h => ⟨hx x h, hl x h⟩, rfl, rfl⟩
    · rintro _ ⟨g1, g2⟩ x r ⟨ys, o, h1, h2, h3, h4⟩
      cases ys with
      | nil => cases h1
      | cons y ys =>
        obtain ⟨t, k0⟩ := y
        injection h1 with h1 h5; subst h1 h5
        dsimp only at h3; subst h3
        run []
        generalize hR2 : whileX Wsh _ n _ _ = R2
        have hw : ∃ (v : V7) (o2 : List (List (T × Option T))) (c : List (T × Option T)), R2.1 = .ok v ∧ v.2.2.2.2.1 = .name "pairs" ∧ R2.2 = ⟨ys.map fun x => .str x.1, some (o2.map lV), some (c.map pV)⟩ ∧ o2 ++ (if c = [] then [] else [c]) = o ++ bunch k0 [] := by
          rw [← hR2]
          refine while_rel Wsh _ (fun (b : V7) s => ∃ (t : T) (l : List Item) (o2 : List (List (T × Option T))) (c : List (T × Option T)), b.2.1 = .str t ∧ b.2.2.2.2.1 = .name "pairs" ∧ Reads t l ∧ s = ⟨ys.map fun x => .str x.1, some (o2.map lV), some (c.map pV)⟩ ∧ o2 ++ bunch l c = o ++ bunch k0 [])
            (fun (b : V7) _ => match b.2.1 with | .str t => t.length | _ => 0)
            (fun r s => ∃ (v : V7) (o2 : List (List (T × Option T))) (c : List (T × Option T)), r = .ok v ∧ v.2.2.2.2.1 = .name "pairs" ∧ s = ⟨ys.map fun x => .str x.1, some (o2.map lV), some (c.map pV)⟩ ∧ o2 ++ (if c = [] then [] else [c]) = o ++ bunch k0 []) ?_ n _ _ ⟨t, k0, o, [], rfl, rfl, (h2 (t, k0) (by simp)).1, rfl, rfl⟩ (h2 (t, k0) (by simp)).2
          rintro ⟨v1, tx, v3, v4, p, v6, v7⟩ s ⟨t, k, o2, c, e1, e2, h1, rfl, h3⟩
          dsimp only at e1 e2 ⊢
          subst e1 e2
          run [isE]
          cases h1 with
          | nil =>
            rw [ite_eq_right (by simp)]
            refine ⟨_, o2, c, rfl, rfl, rfl, ?_⟩
            rw [← h3]; cases c <;> rfl
          | @cons t r i k ht hf hr =>
            rw [ite_eq_left (by simpa using ht)]
            have hnx := next_of hf
            have hlt := (first_len hf).1
            rw [bunch_cons] at h3
            unfold next at hnx
            cases htok : tokM t with
            | some p =>
              obtain ⟨nm, u⟩ := p
              rw [htok] at hnx; dsimp only at hnx
              obtain ⟨hp1, hp2⟩ := Prod.mk.inj hnx
              subst hp1 hp2
              obtain ⟨p0, hp⟩ := tokM_ex htok
              have e0 : t.take 0 ++ t.drop (t.length - u.length) = u := by rw [hp]; exact mat_rest nm
              dsimp only [List.nil_append] at h3
              cases hq : quoM u with
              | some p =>
                obtain ⟨q, w⟩ := p
                obtain ⟨p1, hp1⟩ := quoM_ex hq
                have e1 : u.take 0 ++ u.drop (u.length - w.length) = w := by rw [hp1]; exact mat_rest nm
                have hv : valOf u = (some (unesc q), w) := by unfold valOf; rw [hq]
                rw [hv] at h3 hr hlt
                run2 [htok, e0, hq, e1]
                exact ⟨⟨w, k, o2, c ++ [(nm, some (unesc q))], rfl, rfl, hr, by simp [pV], h3⟩, hlt⟩
              | none =>
                cases hm : valM u with
                | some p =>
                  obtain ⟨q, w⟩ := p
                  obtain ⟨⟨p1, hp1⟩, hs⟩ := valM_ex hm
                  have e1 : u.take 0 ++ u.drop (u.length - w.length) = w := by rw [hp1]; exact mat_rest nm
                  have hv : valOf u = (some q, w) := by unfold valOf; rw [hq, hm]
                  rw [hv] at h3 hr hlt
                  run2 [htok, e0, hq, e1, hm, hs]
                  exact ⟨⟨w, k, o2, c ++ [(nm, some q)], rfl, rfl, hr, by simp [pV], h3⟩, hlt⟩
                | none =>
                  have hv : valOf u = (none, u) := by unfold valOf; rw [hq, hm]
                  rw [hv] at h3 hr hlt
                  run2 [htok, e0, hq, hm]
                  exact ⟨⟨u, k, o2, c ++ [(nm, none)], rfl, rfl, hr, by simp [pV], h3⟩, hlt⟩
            | none =>
              rw [htok] at hnx; dsimp only at hnx
              by_cases hc : (t.dropWhile isSpace).head? = some 44
              · rw [ite_eq_left hc] at hnx
                obtain ⟨hp1, hp2⟩ := Prod.mk.inj hnx
                subst hp1 hp2
                have e1 : (lstrip t).drop (bound (lstrip t).length 1) = (t.dropWhile isSpace).tail := by
                  unfold lstrip bound
                  cases t.dropWhile isSpace with | nil => rfl | cons c l => simp
                dsimp only at h3
                by_cases hcu : c = []
                · subst hcu
                  have b1 := (lsp t).trans (decide_eq_true hc)
                  have b2 : (!(([] : List (T × Option T)).map pV).isEmpty) = false := rfl
                  run2 [htok, b1, b2, e1]
                  exact ⟨⟨_, k, o2, [], rfl, rfl, hr, rfl, h3⟩, hlt⟩
                · have b1 := (lsp t).trans (decide_eq_true hc)
                  have b2 := (isEL c).trans (decide_eq_true hcu)
                  run2 [htok, b1, b2, e1]
                  refine ⟨⟨_, k, o2 ++ [c], [], rfl, rfl, hr, by simp [lV], ?_⟩, hlt⟩
                  rw [ite_eq_right hcu] at h3; rw [← h3]; simp
              · rw [ite_eq_right hc] at hnx
                obtain ⟨hp1, hp2⟩ := Prod.mk.inj hnx
                subst hp1 hp2
                dsimp only [List.nil_append] at h3
                have b1 := (lsp t).trans (decide_eq_false hc)
                have b2 : decide ((1 : Int) > 0) = true := rfl
                run2 [htok, b1, b2]
                exact ⟨⟨_, k, o2, c, rfl, rfl, hr, rfl, h3⟩, hlt⟩
        obtain ⟨v, o2, c, h5, h6, h7, h8⟩ := hw
        rcases R2 with ⟨r2, s2⟩
        dsimp only at h5 h7
        subst h5 h7
        obtain ⟨v1, v2, v3, v4, v5, v6⟩ := v
        dsimp only at h6; subst h6
        by_cases hcu : c = []
        · subst hcu
          have b2 : (!(([] : List (T × Option T)).map pV).isEmpty) = false := rfl
          run2 [b2]
          exact ⟨(_, _), rfl, ys, o2, rfl, fun x hx => h2 x (by simp [hx]), rfl, by rw [← h4, List.flatMap_cons, ← List.append_assoc, ← h8]; simp⟩
        · have b2 := (isEL c).trans (decide_eq_true hcu)
          run2 [b2]
          exact ⟨(_, _), rfl, ys, o2 ++ [c], rfl, fun x hx => h2 x (by simp [hx]), by simp [lV], by rw [← h4, List.flatMap_cons, ← List.append_assoc, ← h8]; simp [hcu]⟩
    · rintro _ ⟨g1, g2⟩ ⟨ys, o, h1, h2, h3, h4⟩
      cases ys with
      | cons y ys => cases h1
      | nil => exact ⟨rfl, by rw [← h4]; simpa using h3⟩
  rcases R with ⟨r, s⟩
  dsimp only at key
  obtain ⟨rfl, h⟩ := key
  exact ⟨s, rfl, h⟩
end PyLean.CoreLibs.ValMod.Wo
