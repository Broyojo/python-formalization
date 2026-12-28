import PyLean.CoreLibs.ValMod.Words2
import PyLean.CoreLibs.ValMod.Robots5
import PyLean.CoreLibs.ValMod.DateValues

/-! `parse_ns_headers`, Lib/http/cookiejar.py:468-533, on actual texts -/

namespace PyLean.CoreLibs.ValMod.Wo

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-- The names that count in any case of their letters -/
def known : List T := [cs "expires", cs "domain", cs "path", cs "secure", cs "version", cs "port", cs "max-age"]
/-- `t.partition("=")` -/
def partV (t : T) : V := if 61 ∈ t then .tup [.str (t.takeWhile (· ≠ 61)), .str [61], .str (t.dropWhile (· ≠ 61)).tail] else .tup [.str t, .str [], .str []]
def enumV : Nat → List V → List V
  | _, [] => []
  | i, x :: l => .tup [.int i, x] :: enumV (i + 1) l
structure Nsh where
  outer : List V
  inner : List V
  out : Option (List V)
  cur : Option (List V)
section
-- `h t` is `http2time(t)`: its value, or the exception that it raises
variable (h : T → Except V V)
def nsT (n : String) (a : List V) : Option (M Nsh V V) := match n, a with
  | "[]", [] => some fun s => match s.out with | none => (.ok (.name "result"), { s with out := some [] }) | some _ => (.ok (.name "pairs"), { s with cur := some [] })
  | "iter(_)", [.lst l] => some fun s => match s.cur with | none => (.ok (.name "headers"), { s with outer := l }) | some _ => (.ok (.name "params"), { s with inner := l })
  | "_.split(_)", [.str t, .str u] => some (pure (.lst ((TextLibs.Url.splitOn u t).map .str)))
  | "enumerate(_)", [.lst l] => some (pure (.lst (enumV 0 l)))
  | "_.strip()", [.str t] => some (pure (.str (strip t)))
  | "_.lower()", [.str t] => some (pure (.str (lower t)))
  | "_.partition(_)", [.str t, .str [61]] => some (pure (partV t))
  | "strip_quotes(_)", [.str t] => some fun s => ((stripQuotes W0 (.str t) ()).1, s)
  | "http2time(_)", [.str t] => some fun s => (h t, s)
  | "_.append(_)", [.name "pairs", v] => some fun s => match s.cur with | some l => (.ok .none, { s with cur := some (l ++ [v]) }) | none => unmodelled s
  | "_.append(_)", [.name "result", .name "pairs"] => some fun s => match s.out, s.cur with | some o, some l => (.ok .none, { s with out := some (o ++ [.lst l]), cur := some l }) | _, _ => unmodelled s
  | _, _ => none
def nsC (n : String) (a : List V) : Option Bool := match n, a with
  | "_ in _", [.str a, .tup l] => some (l.any fun v => match v with | .str b => a == b | _ => false)
  | n, a => cmps n a
def Wns : World Nsh V := { vW (nsT h) nsC with
  truth := fun v s => match v with | .name "pairs" => (match s.cur with | some l => (.ok !l.isEmpty, s) | none => unmodelled s) | v => (.ok (truthV v), s)
  next := fun v s => match v with
    | .name "headers" => (match s.outer with | x :: r => (.ok (some x), { s with outer := r }) | [] => (.ok none, s))
    | _ => (match s.inner with | x :: r => (.ok (some x), { s with inner := r }) | [] => (.ok none, s)) }
section
variable (t u : T) (i o l a : List V) (c d : Option (List V)) (v : V) (x y : Int) (s : Nsh)
@[vrun ↓] theorem ns_new0 : (Wns h).call "[]" [] ⟨o, i, none, c⟩ = (.ok (.name "result"), ⟨o, i, some [], c⟩) := rfl
@[vrun ↓] theorem ns_new : (Wns h).call "[]" [] ⟨o, i, some l, c⟩ = (.ok (.name "pairs"), ⟨o, i, some l, some []⟩) := rfl
@[vrun] theorem ns_split : (Wns h).call "_.split(_)" [.str t, .str u] = pure (.lst ((TextLibs.Url.splitOn u t).map .str)) := rfl
@[vrun] theorem ns_enum : (Wns h).call "enumerate(_)" [.lst l] = pure (.lst (enumV 0 l)) := rfl
@[vrun] theorem ns_strip : (Wns h).call "_.strip()" [.str t] = pure (.str (strip t)) := rfl
@[vrun] theorem ns_lower : (Wns h).call "_.lower()" [.str t] = pure (.str (lower t)) := rfl
@[vrun] theorem ns_part : (Wns h).call "_.partition(_)" [.str t, .str (cs "=")] = pure (partV t) := rfl
@[vrun ↓] theorem ns_quo : (Wns h).call "strip_quotes(_)" [.str t] s = (.ok (.str (unq t)), s) := by
  show ((stripQuotes W0 (.str t) ()).1, s) = _; rw [stripQuotes_v]
@[vrun ↓] theorem ns_http : (Wns h).call "http2time(_)" [.str t] s = (h t, s) := rfl
@[vrun ↓] theorem ns_app : (Wns h).call "_.append(_)" [.name "pairs", v] ⟨o, i, c, some a⟩ = (.ok .none, ⟨o, i, c, some (a ++ [v])⟩) := rfl
@[vrun ↓] theorem ns_app2 : (Wns h).call "_.append(_)" [.name "result", .name "pairs"] ⟨o, i, some l, some a⟩ = (.ok .none, ⟨o, i, some (l ++ [.lst a]), some a⟩) := rfl
@[vrun ↓] theorem ns_pairs : (Wns h).truth (.name "pairs") ⟨o, i, c, some a⟩ = (.ok !a.isEmpty, ⟨o, i, c, some a⟩) := rfl
@[vrun] theorem ns_tb (b : Bool) : (Wns h).truth (.bool b) = pure b := rfl
@[vrun] theorem ns_ts : (Wns h).truth (.str t) = pure !t.isEmpty := rfl
@[vrun] theorem ns_none : (Wns h).none = .none := rfl
@[vrun] theorem ns_bool (b : Bool) : (Wns h).bool b = .bool b := rfl
@[vrun] theorem ns_int : (Wns h).int x = .int x := rfl
@[vrun] theorem ns_isNone : (Wns h).isNone v = isNoneV v := id rfl
@[vrun] theorem ns_s (n : String) : World.s (Wns h) n = .str (cs n) := rfl
@[vrun] theorem ns_tup (l : List V) : (Wns h).tup l = .tup l := rfl
@[vrun] theorem ns_items : (Wns h).items v = itemsV v := rfl
@[vrun] theorem ns_eqi : (Wns h).test "_ == _" [.int x, .int y] = pure (x == y) := rfl
@[vrun] theorem ns_nei : (Wns h).test "_ != _" [.int x, .int y] = pure (x != y) := rfl
@[vrun] theorem ns_eqs : (Wns h).test "_ == _" [.str t, .str u] = pure (t == u) := rfl
theorem ns_in : (Wns h).test "_ in _" [.str t, .tup [.str (cs "expires"), .str (cs "domain"), .str (cs "path"), .str (cs "secure"), .str (cs "version"), .str (cs "port"), .str (cs "max-age")]] = pure (known.contains t) := by
  show pure ((known.map V.str).any _) = _
  rw [List.any_map]
  congr 1
  generalize known = l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.any_cons, List.contains_cons, ih]; rfl
end

/-! ### What a header says -/

/-- A parameter: the name before the first `=`, and the value after it, both without blanks at their ends; without a `=` there is no value. -/
def Param (p k : T) (v : Option T) : Prop := (61 ∉ p ∧ k = strip p ∧ v = none) ∨ ∃ a b, p = a ++ 61 :: b ∧ 61 ∉ a ∧ k = strip a ∧ v = some (strip b)
def param (p : T) : T × Option T := (strip (p.takeWhile (· ≠ 61)), if 61 ∈ p then some (strip (p.dropWhile (· ≠ 61)).tail) else none)
def optS : Option T → V | some v => .str v | none => .none
/-- What a parameter after the first one gives: a known name in lower case; the version without quotes; the time of `expires` -/
def attrOf (p : T × Option T) : Except V (T × V) :=
  let k := if lower p.1 ∈ known then lower p.1 else p.1
  match p.2 with
  | none => .ok (k, .none)
  | some v => if k = cs "version" then .ok (k, .str (unq v)) else if k = cs "expires" then (h (unq v)).map fun t => (k, t) else .ok (k, .str v)
def kvV (p : T × V) : V := .tup [.str p.1, p.2]
/-- The pairs of a header with these parameters: none if the first has no name; those without a name are passed over; version 0 if none is said -/
def pairsOf : List T → Except V (List (T × V))
  | [] => .ok []
  | p :: ps => if (param p).1 = [] then .ok [] else do
    let al ← ((ps.map param).filter (·.1 ≠ [])).mapM (attrOf h)
    return ((param p).1, optS (param p).2) :: al ++ (if al.any (·.1 = cs "version") = true then [] else [(cs "version", .str (cs "0"))])
/-- The headers in order, without those that give no pairs -/
def allOf (hs : List (List T)) : Except V V := do return .lst (((← hs.mapM (pairsOf h)).filter (· ≠ [])).map fun l => .lst (l.map kvV))

theorem param_is (p : T) : Param p (param p).1 (param p).2 ∧ ∀ k v, Param p k v → (k, v) = param p := by
  have key : ∀ (a b : T), 61 ∉ a → param (a ++ 61 :: b) = (strip a, some (strip b)) := by
    intro a b ha
    have := dropW_split (· ≠ 61) a (61 :: b) (by intro c hc; simp; rintro rfl; exact ha hc) (by intro c hc; simp at hc; subst hc; simp)
    unfold param; rw [this.1, this.2, ite_eq_left (by simp)]; rfl
  have key0 : 61 ∉ p → param p = (strip p, none) := by
    intro hp
    have := dropW_split (· ≠ 61) p [] (by intro c hc; simp; rintro rfl; exact hp hc) (by simp)
    rw [List.append_nil] at this
    unfold param; rw [this.2, ite_eq_right hp]
  have split : ∀ p : T, 61 ∈ p → ∃ a b, p = a ++ 61 :: b ∧ 61 ∉ a := by
    clear key0
    intro p hp
    induction p with
    | nil => simp at hp
    | cons c p ih =>
      by_cases hc : c = 61
      · subst hc; exact ⟨[], p, rfl, by simp⟩
      · obtain ⟨a, b, h1, h2⟩ := ih (by simpa [Ne.symm hc] using hp)
        exact ⟨c :: a, b, by rw [h1]; rfl, by simp [h2, Ne.symm hc]⟩
  constructor
  · by_cases hp : 61 ∈ p
    · obtain ⟨a, b, rfl, h2⟩ := split p hp
      rw [key a b h2]; exact .inr ⟨a, b, rfl, h2, rfl, rfl⟩
    · rw [key0 hp]; exact .inl ⟨hp, rfl, rfl⟩
  · rintro k v (⟨h1, rfl, rfl⟩ | ⟨a, b, rfl, h2, rfl, rfl⟩)
    · rw [key0 h1]
    · rw [key a b h2]
theorem part_v (p : T) : ∃ k w : T, partV (strip p) = .tup [.str k, .str (if 61 ∈ p then [61] else []), .str w] ∧ strip k = (param p).1 ∧ (if 61 ∈ p then some (strip w) else none) = (param p).2 := by
  obtain ⟨h, -⟩ := param_is p
  rcases h with ⟨h1, h2, h3⟩ | ⟨a, b, e, h2, h3, h4⟩
  · refine ⟨strip p, [], ?_, ?_, ?_⟩
    · unfold partV; rw [ite_eq_right (fun h => h1 (Web.mem_strip h)), ite_eq_right h1]
    · rw [h2]; show strip (rstrip (lstrip p)) = _; rw [Web.strip_r, Web.strip_l]
    · rw [h3, ite_eq_right h1]
  · have hs : strip p = lstrip a ++ 61 :: rstrip b := by rw [e]; unfold strip; rw [Web.lstrip_app a b 61 (by decide), Web.rstrip_app _ b 61 (by decide)]
    have hla : 61 ∉ lstrip a := fun h => h2 ((List.dropWhile_suffix _).subset h)
    have hm : 61 ∈ p := by rw [e]; simp
    refine ⟨lstrip a, rstrip b, ?_, by rw [h3, Web.strip_l], by rw [h4, ite_eq_left hm, Web.strip_r]⟩
    have := dropW_split (· ≠ 61) (lstrip a) (61 :: rstrip b) (by intro c hc; simp; rintro rfl; exact hla hc) (by intro c hc; simp at hc; subst hc; simp)
    unfold partV; rw [hs, ite_eq_left (by simp), this.1, this.2, ite_eq_left hm]; rfl

/-! ### The body -/

/-- The loop over the parameters after the first one -/
def go : List T → List V → Bool → Except V (List V × Bool)
  | [], c, b => .ok (c, b)
  | p :: ps, c, b => if (param p).1 = [] then go ps c b else match attrOf h (param p) with
    | .error e => .error e
    | .ok q => go ps (c ++ [kvV q]) (b || q.1 == cs "version")
theorem ns_61 : (!([61] : T).isEmpty) = true := rfl
theorem beq_dec (a b : T) : (a == b) = decide (a = b) := by rw [Bool.eq_iff_iff]; simp
theorem go_is (ps : List T) : ∀ c b, go h ps c b = (((ps.map param).filter (·.1 ≠ [])).mapM (attrOf h)).map fun al => (c ++ al.map kvV, b || al.any (·.1 = cs "version")) := by
  induction ps with
  | nil => intro c b; simp [go, Except.map, pure, Except.pure]
  | cons p ps ih =>
    intro c b
    unfold go
    by_cases hp : (param p).1 = []
    · rw [ite_eq_left hp, ih, List.map_cons, List.filter_cons, ite_eq_right (by simp [hp])]
    · rw [ite_eq_right hp, List.map_cons, List.filter_cons, ite_eq_left (by simp [hp]), List.mapM_cons]
      cases ha : attrOf h (param p) with
      | error e => rfl
      | ok q =>
        dsimp only; rw [ih]
        cases hm : ((ps.map param).filter (·.1 ≠ [])).mapM (attrOf h) with
        | error e => rfl
        | ok al => show Except.ok _ = Except.ok _; simp [beq_dec, Bool.or_assoc]
theorem pairs_go (p0 : T) (ps : List T) : (pairsOf h (p0 :: ps)).map (·.map kvV) = if (param p0).1 = [] then .ok [] else (go h ps [kvV ((param p0).1, optS (param p0).2)] false).map fun q => if q.2 = true then q.1 else q.1 ++ [kvV (cs "version", .str (cs "0"))] := by
  rw [pairsOf]
  by_cases hk : (param p0).1 = []
  · rw [ite_eq_left hk, ite_eq_left hk]; rfl
  · rw [ite_eq_right hk, ite_eq_right hk, go_is]
    cases hm : ((ps.map param).filter (·.1 ≠ [])).mapM (attrOf h) with
    | error e => rfl
    | ok al =>
      show Except.ok _ = Except.ok _
      congr 1
      simp only [Bool.false_or]
      split <;> simp
abbrev N7 := V × V × V × V × V × V × V
theorem enum_len (l : List V) : ∀ i, (enumV i l).length = l.length := by induction l with | nil => intro i; rfl | cons x l ih => intro i; simp [enumV, ih]
theorem parseNs_v (n : Nat) (hs : List T) (hn : hs.length < n) (hl : ∀ t ∈ hs, t.length + 1 < n) :
    ∃ r s', parseNsHeaders (Wns h) n (.lst (hs.map .str)) ⟨[], [], none, none⟩ = (r, s') ∧ (match r with | .ok v => v = .name "result" ∧ ∃ o, s'.out = some o ∧ allOf h (hs.map (fields 59)) = .ok (.lst o) | .error e => allOf h (hs.map (fields 59)) = .error e) := by
  unfold parseNsHeaders
  run []
  generalize hR : overE (Wns h) n _ _ _ _ _ = R
  have key : match R.1 with | .ok _ => ∃ o, R.2.out = some o ∧ allOf h (hs.map (fields 59)) = .ok (.lst o) | .error e => allOf h (hs.map (fields 59)) = .error e := by
    rw [← hR]
    refine for_rel (G := List V × Option (List V) × Option (List V)) (Wns h) (.lst (hs.map .str)) (.name "headers") ⟨[], [], some [], none⟩ (fun l g => ⟨l, g.1, g.2.1, g.2.2⟩) (hs.map .str) ([], some [], none) rfl (fun _ _ _ => rfl) (fun _ => rfl) _ _
      (fun l _ g => ∃ (ys o : List T) (ls : List (List (T × V))), l = ys.map .str ∧ (∀ x ∈ ys, x.length + 1 < n) ∧ g.2.1 = some ((ls.filter (· ≠ [])).map fun l => .lst (l.map kvV)) ∧ o ++ ys = hs ∧ (o.map (fields 59)).mapM (pairsOf h) = .ok ls)
      (fun (r : Except V Unit) (s : Nsh) => match r with | .ok _ => ∃ o, s.out = some o ∧ allOf h (hs.map (fields 59)) = .ok (.lst o) | .error e => allOf h (hs.map (fields 59)) = .error e) ?_ ?_ n (by simpa using hn) () ⟨hs, [], [], rfl, hl, rfl, rfl, rfl⟩
    · rintro _ ⟨g1, g2, g3⟩ x r ⟨ys, o, ls, h1, h2, h3, h4, h5⟩
      cases ys with
      | nil => cases h1
      | cons t ys =>
        injection h1 with h1 h6; subst h1 h6
        dsimp only at h3; subst h3
        generalize hO : List.map (fun l => V.lst (l.map kvV)) (ls.filter (· ≠ [])) = O
        run []
        rw [show cs ";" = [59] from rfl, fields_eq]
        generalize hR2 : overE (Wns h) n _ _ _ _ _ = R2
        obtain ⟨p0, ps, hf⟩ : ∃ p0 ps, fields 59 t = p0 :: ps := by rw [← fields_eq]; exact List.exists_cons_of_ne_nil (TextLibs.Url.splitOn_ne_nil _ _)
        have hlen : (p0 :: ps).length < n := by have := split_len 59 t; rw [fields_eq, hf] at this; have := h2 t (by simp); omega
        rw [hf] at hR2
        have hw : match R2.1 with
            | .ok v => ∃ i c b, R2.2 = ⟨ys.map .str, i, some O, some c⟩ ∧ v.2.2.2.2.2.2 = .bool b ∧ (if (param p0).1 = [] then c = [] else go h ps [kvV ((param p0).1, optS (param p0).2)] false = .ok (c, b))
            | .error e => (param p0).1 ≠ [] ∧ go h ps [kvV ((param p0).1, optS (param p0).2)] false = .error e := by
          rw [← hR2]
          refine for_rel (G := List V) (Wns h) (.lst (enumV 0 ((p0 :: ps).map .str))) (.name "params") ⟨ys.map .str, g1, some O, some []⟩ (fun l g => ⟨ys.map .str, l, some O, some g⟩) (enumV 0 ((p0 :: ps).map .str)) [] rfl (fun _ _ _ => rfl) (fun _ => rfl) _ _
            (fun l (b : N7) g => (l = enumV 0 ((p0 :: ps).map .str) ∧ g = [] ∧ b.2.2.2.2.2.2 = .bool false) ∨ ∃ i zs v, (param p0).1 ≠ [] ∧ l = enumV (i + 1) (zs.map .str) ∧ b.2.2.2.2.2.2 = .bool v ∧ go h ps [kvV ((param p0).1, optS (param p0).2)] false = go h zs g v)
            (fun (r : Except V N7) (s : Nsh) => match r with
              | .ok v => ∃ i c b, s = ⟨ys.map .str, i, some O, some c⟩ ∧ v.2.2.2.2.2.2 = .bool b ∧ (if (param p0).1 = [] then c = [] else go h ps [kvV ((param p0).1, optS (param p0).2)] false = .ok (c, b))
              | .error e => (param p0).1 ≠ [] ∧ go h ps [kvV ((param p0).1, optS (param p0).2)] false = .error e) ?_ ?_ n (by rw [enum_len]; simpa using hlen) (V.none, V.none, V.none, V.none, V.none, V.none, V.bool false) (.inl ⟨rfl, rfl, rfl⟩)
          · rintro ⟨b1, b2, b3, b4, b5, b6, b7⟩ g x r (⟨h6, rfl, h8⟩ | ⟨i, zs, v, h6, h7, h8, h9⟩)
            · dsimp only at h8; subst h8
              rw [List.map_cons] at h6; unfold enumV at h6
              injection h6 with h6 h7; subst h6 h7
              obtain ⟨k, w, q1, q2, q3⟩ := part_v p0
              have b1 : (((0 : Nat) : Int) == 0) = true := rfl
              have b2 : (((0 : Nat) : Int) != 0) = false := rfl
              by_cases hk : (param p0).1 = []
              · run2 [q1, q2, hk, b1, b2]
                exact ⟨_, _, _, rfl, rfl, by first | rfl | rw [ite_eq_left hk]⟩
              · have b3 := (isE (param p0).1).trans (decide_eq_true hk)
                by_cases hm : 61 ∈ p0
                · rw [ite_eq_left hm] at q1 q3
                  run2 [q1, q2, b1, b2, b3]
                  exact ⟨_, rfl, .inr ⟨0, ps, false, hk, rfl, rfl, by rw [← q3]; rfl⟩⟩
                · rw [ite_eq_right hm] at q1 q3
                  run2 [q1, q2, b1, b2, b3]
                  exact ⟨_, rfl, .inr ⟨0, ps, false, hk, rfl, rfl, by rw [← q3]; rfl⟩⟩
            · dsimp only at h8; subst h8
              cases zs with
              | nil => cases h7
              | cons p zs =>
                rw [List.map_cons] at h7; unfold enumV at h7
                injection h7 with h7 h10; subst h7 h10
                obtain ⟨k, w, q1, q2, q3⟩ := part_v p
                have b1 : (((i + 1 : Nat) : Int) == 0) = false := by simp; omega
                have b2 : (((i + 1 : Nat) : Int) != 0) = true := by show (!_) = true; rw [b1]; rfl
                rw [go] at h9
                by_cases hk : (param p).1 = []
                · rw [ite_eq_left hk] at h9
                  run2 [q1, q2, hk, b1, b2]
                  exact ⟨_, rfl, .inr ⟨i + 1, zs, v, h6, rfl, rfl, h9⟩⟩
                · have b3 := (isE (param p).1).trans (decide_eq_true hk)
                  rw [ite_eq_right hk] at h9
                  have fin : ∀ (K : T) (x : V) (bv : Bool), attrOf h (param p) = .ok (K, x) → bv = (v || K == cs "version") → ∀ b' : N7, b'.2.2.2.2.2.2 = .bool bv →
                      ∃ g', (⟨ys.map .str, enumV (i + 1 + 1) (zs.map .str), some O, some (g ++ [V.tup [.str K, x]])⟩ : Nsh) = ⟨ys.map .str, enumV (i + 1 + 1) (zs.map .str), some O, some g'⟩ ∧
                        ((enumV (i + 1 + 1) (zs.map .str) = enumV 0 ((p0 :: ps).map .str) ∧ g' = [] ∧ b'.2.2.2.2.2.2 = .bool false) ∨ ∃ i' zs' v', (param p0).1 ≠ [] ∧ enumV (i + 1 + 1) (zs.map .str) = enumV (i' + 1) (zs'.map .str) ∧ b'.2.2.2.2.2.2 = .bool v' ∧ go h ps [kvV ((param p0).1, optS (param p0).2)] false = go h zs' g' v') := by
                    intro K x bv ha hbv b' hb'
                    rw [ha] at h9
                    exact ⟨_, rfl, .inr ⟨i + 1, zs, bv, h6, rfl, hb', by rw [hbv]; exact h9⟩⟩
                  have bad : ∀ e, attrOf h (param p) = .error e → (param p0).1 ≠ [] ∧ go h ps [kvV ((param p0).1, optS (param p0).2)] false = .error e := by
                    intro e he; rw [he] at h9; exact ⟨h6, h9⟩
                  clear h9
                  unfold attrOf at fin bad
                  rw [← q3] at fin bad
                  generalize (param p).1 = k0 at *
                  have hmem : (lower k0 ∈ known) = (known.contains (lower k0) = true) := by simp
                  simp only [hmem] at fin bad
                  have key : ∀ K, (if known.contains (lower k0) = true then lower k0 else k0) = K → (known.contains (lower k0) = true ∧ K = lower k0) ∨ (known.contains (lower k0) = false ∧ K = k0) := by
                    intro K hK; cases hc : known.contains (lower k0) <;> rw [hc] at hK <;> simp at hK <;> simp [hK]
                  generalize hK : (if known.contains (lower k0) = true then lower k0 else k0) = K at fin bad
                  rcases key K hK with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> clear key hK hmem
                  · by_cases hm : 61 ∈ p
                    · rw [ite_eq_left hm] at q1 fin bad
                      dsimp only at fin bad
                      split at fin
                      · rename_i k1
                        have e1 : ((lower k0 == cs "version") : Bool) = true := by rw [k1]; rfl
                        run2 [q1, q2, b1, b2, b3, ns_61, ns_in, hc, e1]
                        exact fin _ _ true rfl (by simp [k1]) (_, _, _, _, _, _, _) rfl
                      · rename_i k1
                        have e1 : ((lower k0 == cs "version") : Bool) = false := by rw [beq_dec]; exact decide_eq_false k1
                        rw [ite_eq_right k1] at bad
                        split at fin
                        · rename_i k2
                          have e2 : ((lower k0 == cs "expires") : Bool) = true := by rw [k2]; rfl
                          rw [ite_eq_left k2] at bad
                          cases hx : h (unq (strip w)) with
                          | error e =>
                            rw [hx] at bad
                            run2 [q1, q2, b1, b2, b3, ns_61, ns_in, hc, e1, e2, hx]
                            exact bad _ rfl
                          | ok z =>
                            rw [hx] at fin
                            run2 [q1, q2, b1, b2, b3, ns_61, ns_in, hc, e1, e2, hx]
                            exact fin _ _ v rfl (by rw [e1, Bool.or_false]) (_, _, _, _, _, _, _) rfl
                        · rename_i k2
                          have e2 : ((lower k0 == cs "expires") : Bool) = false := by rw [beq_dec]; exact decide_eq_false k2
                          run2 [q1, q2, b1, b2, b3, ns_61, ns_in, hc, e1, e2]
                          exact fin _ _ v rfl (by rw [e1, Bool.or_false]) (_, _, _, _, _, _, _) rfl
                    · rw [ite_eq_right hm] at q1 fin bad
                      dsimp only at fin bad
                      cases e1 : (lower k0 == cs "version") <;> cases e2 : (lower k0 == cs "expires") <;>
                        run2 [q1, q2, b1, b2, b3, ns_61, ns_in, hc, e1, e2] <;> first | exact fin _ _ v rfl (by rw [e1, Bool.or_false]) (_, _, _, _, _, _, _) rfl | exact fin _ _ true rfl (by rw [e1, Bool.or_true]) (_, _, _, _, _, _, _) rfl
                  · by_cases hm : 61 ∈ p
                    · rw [ite_eq_left hm] at q1 fin bad
                      dsimp only at fin bad
                      split at fin
                      · rename_i k1
                        have e1 : ((K == cs "version") : Bool) = true := by rw [k1]; rfl
                        run2 [q1, q2, b1, b2, b3, ns_61, ns_in, hc, e1]
                        exact fin _ _ true rfl (by simp [k1]) (_, _, _, _, _, _, _) rfl
                      · rename_i k1
                        have e1 : ((K == cs "version") : Bool) = false := by rw [beq_dec]; exact decide_eq_false k1
                        rw [ite_eq_right k1] at bad
                        split at fin
                        · rename_i k2
                          have e2 : ((K == cs "expires") : Bool) = true := by rw [k2]; rfl
                          rw [ite_eq_left k2] at bad
                          cases hx : h (unq (strip w)) with
                          | error e =>
                            rw [hx] at bad
                            run2 [q1, q2, b1, b2, b3, ns_61, ns_in, hc, e1, e2, hx]
                            exact bad _ rfl
                          | ok z =>
                            rw [hx] at fin
                            run2 [q1, q2, b1, b2, b3, ns_61, ns_in, hc, e1, e2, hx]
                            exact fin _ _ v rfl (by rw [e1, Bool.or_false]) (_, _, _, _, _, _, _) rfl
                        · rename_i k2
                          have e2 : ((K == cs "expires") : Bool) = false := by rw [beq_dec]; exact decide_eq_false k2
                          run2 [q1, q2, b1, b2, b3, ns_61, ns_in, hc, e1, e2]
                          exact fin _ _ v rfl (by rw [e1, Bool.or_false]) (_, _, _, _, _, _, _) rfl
                    · rw [ite_eq_right hm] at q1 fin bad
                      dsimp only at fin bad
                      cases e1 : (K == cs "version") <;> cases e2 : (K == cs "expires") <;>
                        run2 [q1, q2, b1, b2, b3, ns_61, ns_in, hc, e1, e2] <;> first | exact fin _ _ v rfl (by rw [e1, Bool.or_false]) (_, _, _, _, _, _, _) rfl | exact fin _ _ true rfl (by rw [e1, Bool.or_true]) (_, _, _, _, _, _, _) rfl
          · rintro ⟨b1, b2, b3, b4, b5, b6, b7⟩ g (⟨h6, rfl, h8⟩ | ⟨i, zs, v, h6, h7, h8, h9⟩)
            · cases h6
            · cases zs with
              | cons _ _ => cases h7
              | nil => exact ⟨_, _, _, rfl, h8, by rw [ite_eq_right h6, h9]; rfl⟩
        have hpo := pairs_go h p0 ps
        have hall : ∀ e, pairsOf h (p0 :: ps) = .error e → allOf h (hs.map (fields 59)) = .error e := by
          intro e he
          unfold allOf
          rw [← h4, List.map_append, List.mapM_append, h5, List.map_cons, List.mapM_cons, hf, he]; rfl
        have hnext : ∀ l, pairsOf h (p0 :: ps) = .ok l → ((o ++ [t]).map (fields 59)).mapM (pairsOf h) = .ok (ls ++ [l]) := by
          intro l hl'
          rw [List.map_append, List.mapM_append, h5, List.map_cons, List.mapM_cons, hf, hl']; rfl
        rcases R2 with ⟨r2, s2⟩
        cases r2 with
        | error e =>
          run2 []
          rw [ite_eq_right hw.1, hw.2] at hpo
          refine hall e ?_
          cases hq : pairsOf h (p0 :: ps) with
          | ok l => rw [hq] at hpo; cases hpo
          | error e' => rw [hq] at hpo; cases hpo; rfl
        | ok v =>
          obtain ⟨i, c, b, rfl, h7, h8⟩ := hw
          obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := v
          dsimp only at h7; subst h7
          by_cases hk : (param p0).1 = []
          · rw [ite_eq_left hk] at h8 hpo
            subst h8
            have b1 : (!([] : List V).isEmpty) = false := rfl
            run2 [b1]
            have hq : pairsOf h (p0 :: ps) = .ok [] := by rw [pairsOf, ite_eq_left hk]
            exact ⟨(_, _, _), rfl, ys, o ++ [t], ls ++ [[]], rfl, fun x hx => h2 x (by simp [hx]), by simp [← hO], by simp [← h4], hnext _ hq⟩
          · rw [ite_eq_right hk] at h8 hpo
            rw [h8] at hpo
            obtain ⟨c', hc'⟩ : ∃ c', c = kvV ((param p0).1, optS (param p0).2) :: c' := by
              rw [go_is] at h8
              cases hm : ((ps.map param).filter (·.1 ≠ [])).mapM (attrOf h) with
              | error e => rw [hm] at h8; cases h8
              | ok al => rw [hm] at h8; injection h8 with h8; injection h8 with h8; exact ⟨_, h8.symm⟩
            have b1 : (!c.isEmpty) = true := by rw [hc']; rfl
            cases hq : pairsOf h (p0 :: ps) with
            | error e => rw [hq] at hpo; cases hpo
            | ok l =>
              rw [hq] at hpo
              have hpo : l.map kvV = if b = true then c else c ++ [kvV (cs "version", .str (cs "0"))] := Except.ok.inj hpo
              have hl0 : l ≠ [] := by rintro rfl; rw [hc'] at hpo; cases b <;> simp at hpo
              cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hpo <;> run2 [b1] <;>
                exact ⟨(_, _, _), rfl, ys, o ++ [t], ls ++ [l], rfl, fun x hx => h2 x (by simp [hx]), by simp [← hO, hl0, hpo, kvV], by simp [← h4], hnext _ hq⟩
    · rintro _ ⟨g1, g2, g3⟩ ⟨ys, o, ls, h1, h2, h3, h4, h5⟩
      cases ys with
      | cons y ys => cases h1
      | nil =>
        rw [List.append_nil] at h4; subst h4
        exact ⟨_, h3, by unfold allOf; rw [h5]; rfl⟩
  rcases R with ⟨r, s⟩
  dsimp only at key
  cases r with
  | ok u => exact ⟨_, _, rfl, rfl, key⟩
  | error e => exact ⟨_, _, rfl, key⟩
end
end PyLean.CoreLibs.ValMod.Wo
