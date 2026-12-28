import PyLean.CoreLibs.ValMod.UqAuth

/-! # From the pairs of a Set-Cookie header to cookies, on actual values (`Lib/http/cookiejar.py:1403-1601`) -/

namespace PyLean.CoreLibs.ValMod.Jt

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Uq (dget dset dget_dset keys_dset)

/-- The value of a pair: None, a text, a number (the time that `parse_ns_headers` makes of expires), or True -/
inductive Val | missing | text (t : T) | num (n : Int) | yes
deriving DecidableEq

def booleanAttrs : List T := [cs "discard", cs "secure"]
def valueAttrs : List T := [cs "version", cs "expires", cs "max-age", cs "domain", cs "path", cs "port", cs "comment", cs "commenturl"]
def known (k : T) : Bool := valueAttrs.contains k || booleanAttrs.contains k

/-- `str.lower`; `int(text)`, `none` for a ValueError; `self._now` -/
structure Wt where
  lower : T → T
  toInt : T → Option Int
  now : Int

structure Std where
  standard : List (T × Val)
  rest : List (T × Val)
  maxAgeSet : Bool
/-- The end of the loop over the pairs, or `bad_cookie` -/
inductive Loop | ok (s : Std) | bad | raise (e : V)

def typeErr : V := .exc "TypeError" [.str (cs "int() argument must be a string, a bytes-like object or a real number, not 'NoneType'")]
def lowerErr : V := .exc "AttributeError" [.str (cs "'int' object has no attribute 'lower'")]

/-- One turn of the loop (`:1443-1493`) -/
def step (w : Wt) (s : Std) (k : T) (v : Val) : Loop :=
  let lc := w.lower k
  let k := if known lc then lc else k
  let v := if booleanAttrs.contains k ∧ v = .missing then .yes else v
  if (dget s.standard k).isSome then .ok s
  else if k = cs "domain" ∧ v = .missing then .bad
  else match (if k = cs "domain" then (match v with | .text t => .ok (.text (w.lower t)) | _ => .error lowerErr) else .ok v : Except V Val) with
  | .error e => .raise e
  | .ok v =>
    if k = cs "expires" ∧ s.maxAgeSet = true then .ok s
    else if k = cs "expires" ∧ v = .missing then .ok s
    else if k = cs "max-age" then match v with
      | .missing => .raise typeErr
      | .text t => match w.toInt t with
        | none => .bad
        | some n => .ok { s with maxAgeSet := true, standard := dset s.standard (cs "expires") (.num (w.now + n)) }
      | .num n => .ok { s with maxAgeSet := true, standard := dset s.standard (cs "expires") (.num (w.now + n)) }
      | .yes => .ok { s with maxAgeSet := true, standard := dset s.standard (cs "expires") (.num (w.now + 1)) }
    else if valueAttrs.contains k ∨ booleanAttrs.contains k then
      if v = .missing ∧ ¬[cs "port", cs "comment", cs "commenturl"].contains k then .bad
      else .ok { s with standard := dset s.standard k v }
    else .ok { s with rest := dset s.rest k v }
def loop (w : Wt) : Std → List (T × Val) → Loop
  | s, [] => .ok s
  | s, (k, v) :: r => match step w s k v with | .ok s => loop w s r | x => x

abbrev Tup := T × Val × List (T × Val) × List (T × Val)
/-- `_normalized_cookie_tuples(attrs_set)` (`:1403-1498`). A set of pairs has its first pair, the name and the
value of the cookie, by itself. -/
def normTuples (w : Wt) : List ((T × Val) × List (T × Val)) → Except V (List Tup)
  | [] => .ok []
  | ((name, value), ps) :: r => match loop w ⟨[], [], false⟩ ps with
    | .raise e => .error e
    | .bad => normTuples w r
    | .ok s => (normTuples w r).map fun l => (name, value, s.standard, s.rest) :: l

/-! ## The specification -/

/-- The name of an attribute: in lower case if it is one of the ten of the standards, else as it is -/
def norm (w : Wt) (k : T) : T := if known (w.lower k) then w.lower k else k
/-- Pair `p` after the pairs `pre` is a fault that drops the cookie: the first domain, version or path, if it has no
value, or a max-age that is no number. -/
def Faulty (w : Wt) (pre : List (T × Val)) (p : T × Val) : Prop :=
  ((norm w p.1 = cs "domain" ∨ norm w p.1 = cs "version" ∨ norm w p.1 = cs "path") ∧ p.2 = .missing ∧ ∀ q ∈ pre, norm w q.1 ≠ norm w p.1) ∨
  (norm w p.1 = cs "max-age" ∧ ∃ t, p.2 = .text t ∧ w.toInt t = none)
/-- A max-age without a value -/
def NoAge (w : Wt) (p : T × Val) : Prop := norm w p.1 = cs "max-age" ∧ p.2 = .missing
/-- The number that a value of max-age stands for -/
def age (w : Wt) : Val → Int | .text t => (w.toInt t).getD 0 | .num n => n | .yes => 1 | .missing => 0
/-- The first pair of a name, and the last one -/
def firstOf (w : Wt) (ps : List (T × Val)) (k : T) : Option Val := (ps.find? fun p => norm w p.1 == k).map Prod.snd
def lastOf (w : Wt) (ps : List (T × Val)) (k : T) : Option Val := firstOf w ps.reverse k
/-- What the two dicts have for each name -/
structure Reads (w : Wt) (ps : List (T × Val)) (std rest : List (T × Val)) : Prop where
  bool : ∀ k ∈ booleanAttrs, dget std k = (firstOf w ps k).map fun v => if v = .missing then .yes else v
  value : ∀ k ∈ [cs "version", cs "path", cs "port", cs "comment", cs "commenturl"], dget std k = firstOf w ps k
  domain : dget std (cs "domain") = (firstOf w ps (cs "domain")).map fun v => match v with | .text t => .text (w.lower t) | v => v
  expires : dget std (cs "expires") = match lastOf w ps (cs "max-age") with
    | some v => some (.num (w.now + age w v))
    | none => firstOf w (ps.filter fun p => p.2 ≠ .missing) (cs "expires")
  other : ∀ k, known k = false ∨ k = cs "max-age" → dget std k = none
  rest : ∀ k, dget rest k = if known k then none else lastOf w ps k
/-- Two lists of one length, in the relation place by place -/
inductive All2 {A B : Type} (R : A → B → Prop) : List A → List B → Prop
  | nil : All2 R [] []
  | cons {a b l m} : R a b → All2 R l m → All2 R (a :: l) (b :: m)
/-- One set of pairs: the cookie is dropped at the first fault, if there is one; else its dicts are `Reads`. -/
def One (w : Wt) (c : (T × Val) × List (T × Val)) (r : Option Tup) : Prop :=
  ((∃ pre p post, c.2 = pre ++ p :: post ∧ Faulty w pre p) ∧ r = none) ∨
  ((¬∃ pre p post, c.2 = pre ++ p :: post ∧ Faulty w pre p) ∧ ∃ std rest, r = some (c.1.1, c.1.2, std, rest) ∧ Reads w c.2 std rest)
/-- A max-age without a value that comes before every fault -/
def Raises (w : Wt) (ps : List (T × Val)) : Prop :=
  ∃ pre p post, ps = pre ++ p :: post ∧ NoAge w p ∧ ¬∃ a q b, pre = a ++ q :: b ∧ Faulty w a q
/-- **`_normalized_cookie_tuples`**, where the value of a domain is None or a text: for each set of pairs in its
order a tuple as `One` says, nothing for one that is dropped; TypeError if a set `Raises`. -/
def NormSpec (F : Wt → List ((T × Val) × List (T × Val)) → Except V (List Tup)) : Prop :=
  ∀ w cs', (∀ c ∈ cs', ∀ p ∈ c.2, norm w p.1 = cs "domain" → p.2 = .missing ∨ ∃ t, p.2 = .text t) →
    ((∃ c ∈ cs', Raises w c.2) → F w cs' = .error typeErr) ∧
    ((¬∃ c ∈ cs', Raises w c.2) → ∃ rs, All2 (One w) cs' rs ∧ F w cs' = .ok (rs.filterMap id))

theorem firstOf_snoc (w : Wt) (ps : List (T × Val)) (p : T × Val) (k : T) : firstOf w (ps ++ [p]) k = (firstOf w ps k).or (if norm w p.1 = k then some p.2 else none) := by
  unfold firstOf; rw [List.find?_append]
  cases ps.find? fun p => norm w p.1 == k with
  | some x => rfl
  | none => 
    by_cases h : norm w p.1 = k
    · simp [List.find?, h]
    · rw [if_neg h]; simp [List.find?, beq_eq_false_iff_ne.2 h]
theorem lastOf_snoc (w : Wt) (ps : List (T × Val)) (p : T × Val) (k : T) : lastOf w (ps ++ [p]) k = if norm w p.1 = k then some p.2 else lastOf w ps k := by
  unfold lastOf firstOf; rw [List.reverse_append]
  by_cases h : norm w p.1 = k <;> simp [List.find?, h]
theorem firstOf_none {w : Wt} {ps : List (T × Val)} {k : T} : firstOf w ps k = none ↔ ∀ q ∈ ps, norm w q.1 ≠ k := by
  unfold firstOf; simp

/-- The state after the pairs `ps` -/
structure Inv (w : Wt) (ps : List (T × Val)) (s : Std) : Prop where
  reads : Reads w ps s.standard s.rest
  flag : s.maxAgeSet = true ↔ lastOf w ps (cs "max-age") ≠ none

theorem known_iff (k : T) : known k = true ↔ k ∈ booleanAttrs ∨ k ∈ [cs "version", cs "path", cs "port", cs "comment", cs "commenturl"] ∨ k = cs "domain" ∨ k = cs "expires" ∨ k = cs "max-age" := by
  unfold known valueAttrs; simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]; grind

/-- What a turn has to leave, for the name `K` of its pair -/
theorem inv_snoc {w : Wt} {ps : List (T × Val)} {s s' : Std} {p : T × Val} (h : Inv w ps s)
    (hs : ∀ k, k ≠ norm w p.1 → (norm w p.1 = cs "max-age" → k ≠ cs "expires") → dget s'.standard k = dget s.standard k)
    (hr : ∀ k, k ≠ norm w p.1 → dget s'.rest k = dget s.rest k)
    (hf : s'.maxAgeSet = true ↔ norm w p.1 = cs "max-age" ∨ s.maxAgeSet = true)
    (h1 : norm w p.1 ∈ booleanAttrs → dget s'.standard (norm w p.1) = ((firstOf w ps (norm w p.1)).or (some p.2)).map fun v => if v = .missing then .yes else v)
    (h2 : norm w p.1 ∈ [cs "version", cs "path", cs "port", cs "comment", cs "commenturl"] → dget s'.standard (norm w p.1) = (firstOf w ps (norm w p.1)).or (some p.2))
    (h3 : norm w p.1 = cs "domain" → dget s'.standard (cs "domain") = ((firstOf w ps (cs "domain")).or (some p.2)).map fun v => match v with | .text t => .text (w.lower t) | v => v)
    (h4 : norm w p.1 = cs "expires" → dget s'.standard (cs "expires") = match lastOf w ps (cs "max-age") with
      | some v => some (.num (w.now + age w v))
      | none => (firstOf w (ps.filter fun p => p.2 ≠ .missing) (cs "expires")).or (if p.2 = .missing then none else some p.2))
    (h5 : norm w p.1 = cs "max-age" → dget s'.standard (cs "expires") = some (.num (w.now + age w p.2)))
    (h6 : known (norm w p.1) = false ∨ norm w p.1 = cs "max-age" → dget s'.standard (norm w p.1) = none)
    (h7 : dget s'.rest (norm w p.1) = if known (norm w p.1) then none else some p.2) : Inv w (ps ++ [p]) s' := by
  obtain ⟨⟨r1, r2, r3, r4, r5, r6⟩, rf⟩ := h
  refine ⟨⟨fun k hk => ?_, fun k hk => ?_, ?_, ?_, fun k hk => ?_, fun k => ?_⟩, ?_⟩
  · by_cases e : k = norm w p.1
    · subst e; rw [h1 hk, firstOf_snoc, if_pos rfl]
    · rw [hs k e (fun _ e2 => by subst e2; exact absurd hk (by decide)), r1 k hk, firstOf_snoc, if_neg (Ne.symm e), Option.or_none]
  · by_cases e : k = norm w p.1
    · subst e; rw [h2 hk, firstOf_snoc, if_pos rfl]
    · rw [hs k e (fun _ e2 => by subst e2; exact absurd hk (by decide)), r2 k hk, firstOf_snoc, if_neg (Ne.symm e), Option.or_none]
  · by_cases e : norm w p.1 = cs "domain"
    · rw [h3 e, firstOf_snoc, if_pos e]
    · rw [hs _ (Ne.symm e) (fun _ => by decide), r3, firstOf_snoc, if_neg e, Option.or_none]
  · rw [lastOf_snoc]
    by_cases e : norm w p.1 = cs "max-age"
    · rw [if_pos e, h5 e]
    · rw [if_neg e]
      by_cases e2 : norm w p.1 = cs "expires"
      · rw [h4 e2]
        cases lastOf w ps (cs "max-age") with
        | some v => rfl
        | none =>
          dsimp only; rw [List.filter_append]
          by_cases c : p.2 = .missing
          · simp [c]
          · rw [if_neg c, List.filter_cons, if_pos (by simpa using c), List.filter_nil, firstOf_snoc, if_pos e2]
      · rw [hs _ (Ne.symm e2) (fun h => absurd h e), r4]
        cases lastOf w ps (cs "max-age") with
        | some v => rfl
        | none =>
          dsimp only; rw [List.filter_append]
          by_cases c : p.2 = .missing
          · simp [c]
          · rw [List.filter_cons, if_pos (by simpa using c), List.filter_nil, firstOf_snoc, if_neg e2, Option.or_none]
  · by_cases e : k = norm w p.1
    · subst e; exact h6 hk
    · rw [hs k e (fun _ e2 => by subst e2; exact absurd hk (by decide)), r5 k hk]
  · rw [lastOf_snoc]
    by_cases e : k = norm w p.1
    · subst e; rw [h7, if_pos rfl]
    · rw [hr k e, r6, if_neg (Ne.symm e)]
  · rw [hf, rf, lastOf_snoc]; by_cases e : norm w p.1 = cs "max-age" <;> simp [e]

theorem names_ne : (∀ k ∈ booleanAttrs, k ≠ cs "domain" ∧ k ≠ cs "expires" ∧ k ≠ cs "max-age" ∧ k ∉ [cs "version", cs "path", cs "port", cs "comment", cs "commenturl"] ∧ ¬(k = cs "domain" ∨ k = cs "version" ∨ k = cs "path")) ∧
    ∀ k ∈ [cs "version", cs "path", cs "port", cs "comment", cs "commenturl"], k ≠ cs "domain" ∧ k ≠ cs "expires" ∧ k ≠ cs "max-age" ∧ k ∉ booleanAttrs ∧ k ∈ valueAttrs ∧ (k ∈ [cs "port", cs "comment", cs "commenturl"] ∨ k = cs "version" ∨ k = cs "path") := by
  decide

theorem step_spec (w : Wt) (ps : List (T × Val)) (s : Std) (p : T × Val) (h : Inv w ps s) (hd : norm w p.1 = cs "domain" → p.2 = .missing ∨ ∃ t, p.2 = .text t) :
    (NoAge w p ∧ step w s p.1 p.2 = .raise typeErr) ∨ (Faulty w ps p ∧ step w s p.1 p.2 = .bad) ∨
    (¬NoAge w p ∧ ¬Faulty w ps p ∧ ∃ s', step w s p.1 p.2 = .ok s' ∧ Inv w (ps ++ [p]) s') := by
  have hK : (if known (w.lower p.1) then w.lower p.1 else p.1) = norm w p.1 := rfl
  unfold step
  simp only [hK]
  have hi := h.reads
  have hrest : known (norm w p.1) = true → dget s.rest (norm w p.1) = none := fun e => by rw [hi.rest, if_pos e]
  have hff : ∀ k, firstOf w ps k = none → ∀ q ∈ ps, norm w q.1 ≠ k := fun k => firstOf_none.1
  have snoc := @inv_snoc w ps s
  unfold NoAge Faulty
  generalize hk : norm w p.1 = K at *
  obtain ⟨k0, v⟩ := p
  dsimp only at *
  have snoc := fun s' => @snoc s' (k0, v) h
  dsimp only at snoc
  rw [hk] at snoc
  by_cases c1 : K ∈ booleanAttrs
  · -- discard and secure
    obtain ⟨n1, n2, n3, n4, n5⟩ := names_ne.1 K c1
    have kn : known K = true := (known_iff K).2 (.inl c1)
    refine .inr (.inr ⟨by simp [n3], fun h => h.elim (fun h => n5 h.1) (fun h => n3 h.1), ?_⟩)
    have hv := hi.bool K c1
    by_cases c : (dget s.standard K).isSome
    · rw [if_pos c]
      refine ⟨s, rfl, snoc s (fun _ _ _ => rfl) (fun _ _ => rfl) (by simp [n3]) (fun _ => ?_) (fun h => absurd h n4) (fun h => absurd h n1) (fun h => absurd h n2) (fun h => absurd h n3) (fun h => ?_) (by rw [hrest kn, if_pos kn])⟩
      · rw [hv]; rw [hv] at c; cases e : firstOf w ps K with
        | none => rw [e] at c; cases c
        | some x => rfl
      · rcases h with h | h
        · rw [kn] at h; cases h
        · exact absurd h n3
    · have cn : firstOf w ps K = none := by
        cases e : firstOf w ps K with
        | none => rfl
        | some x => rw [hv, e] at c; exact absurd rfl c
      rw [if_neg c, if_neg (fun h => n1 h.1)]
      simp only [if_neg n1, n2, n3, false_and, if_false]
      rw [if_pos (.inr (by simpa using c1)), if_neg (by by_cases e : v = .missing <;> simp [e, c1])]
      refine ⟨_, rfl, snoc _ (fun k hk _ => by rw [dget_dset, if_neg (Ne.symm hk)]) (fun _ _ => rfl) (by simp [n3]) (fun _ => ?_) (fun h => absurd h n4) (fun h => absurd h n1) (fun h => absurd h n2) (fun h => absurd h n3) (fun h => ?_) (by rw [if_pos kn]; exact hrest kn)⟩
      · dsimp only; rw [dget_dset, if_pos rfl, cn]; by_cases e : v = .missing <;> simp [e, c1]
      · rcases h with h | h
        · rw [kn] at h; cases h
        · exact absurd h n3
  have c1' : ¬(booleanAttrs.contains K = true) := by simpa using c1
  simp only [c1', false_and, if_false, Bool.false_eq_true, or_false]
  by_cases c2 : K ∈ [cs "version", cs "path", cs "port", cs "comment", cs "commenturl"]
  · obtain ⟨n1, n2, n3, n4, n5, n6⟩ := names_ne.2 K c2
    have kn : known K = true := (known_iff K).2 (.inr (.inl c2))
    have hv := hi.value K c2
    have h6 : ∀ {P : Prop}, known K = false ∨ K = cs "max-age" → P := fun h => by
      rcases h with h | h
      · rw [kn] at h; cases h
      · exact absurd h n3
    by_cases c : (dget s.standard K).isSome
    · rw [if_pos c]
      rw [hv] at c
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 c
      refine .inr (.inr ⟨by simp [n3], ?_, s, rfl, snoc s (fun _ _ _ => rfl) (fun _ _ => rfl) (by simp [n3]) (fun h => absurd h c1) (fun _ => by rw [hv, hx]; rfl) (fun h => absurd h n1) (fun h => absurd h n2) (fun h => absurd h n3) h6 (by rw [hrest kn, if_pos kn])⟩)
      rintro (⟨_, _, e⟩ | ⟨e, _⟩)
      · rw [firstOf_none.2 e] at hx; cases hx
      · exact n3 e
    · have cn : firstOf w ps K = none := by rw [← hv]; simpa using c
      rw [if_neg c, if_neg (fun h => n1 h.1)]
      simp only [if_neg n1, n2, n3, false_and, if_false]
      rw [if_pos (by simpa using n5)]
      by_cases e : v = .missing ∧ ¬([cs "port", cs "comment", cs "commenturl"].contains K = true)
      · rw [if_pos e]
        have e2 := e.2; rw [List.contains_iff_mem] at e2
        exact .inr (.inl ⟨.inl ⟨.inr (n6.resolve_left e2), e.1, hff K cn⟩, rfl⟩)
      · rw [if_neg e]
        refine .inr (.inr ⟨by simp [n3], ?_, _, rfl, snoc _ (fun k hk _ => by rw [dget_dset, if_neg (Ne.symm hk)]) (fun _ _ => rfl) (by simp [n3]) (fun h => absurd h c1) (fun _ => by rw [dget_dset, if_pos rfl, cn]; rfl) (fun h => absurd h n1) (fun h => absurd h n2) (fun h => absurd h n3) h6 (by rw [if_pos kn]; exact hrest kn)⟩)
        rintro (⟨e1, e2, _⟩ | ⟨e1, _⟩)
        all_goals first | exact n3 e1 | exact e ⟨e2, by rcases e1 with h | h | h <;> (rw [h]; decide)⟩
  by_cases c3 : K = cs "domain"
  · subst c3
    have hv := hi.domain
    have h6 : ∀ {P : Prop}, known (cs "domain") = false ∨ cs "domain" = cs "max-age" → P := fun h => absurd h (by decide)
    by_cases c : (dget s.standard (cs "domain")).isSome
    · rw [if_pos c]
      rw [hv] at c
      obtain ⟨x, hx⟩ : ∃ x, firstOf w ps (cs "domain") = some x := by
        cases e : firstOf w ps (cs "domain") with
        | none => rw [e] at c; cases c
        | some x => exact ⟨x, rfl⟩
      refine .inr (.inr ⟨fun h => absurd h.1 (by decide), ?_, s, rfl, snoc s (fun _ _ _ => rfl) (fun _ _ => rfl) (by simp [show cs "domain" ≠ cs "max-age" by decide]) (fun h => absurd h c1) (fun h => absurd h c2) (fun _ => by rw [hv, hx]; rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) h6 (by rw [hrest (by decide)]; rfl)⟩)
      rintro (⟨_, _, e⟩ | ⟨e, _⟩)
      · rw [firstOf_none.2 e] at hx; cases hx
      · exact absurd e (by decide)
    · have cn : firstOf w ps (cs "domain") = none := by
        cases e : firstOf w ps (cs "domain") with
        | none => rfl
        | some x => rw [hv, e] at c; exact absurd rfl c
      rw [if_neg c]
      rcases hd rfl with e | ⟨t, e⟩
      · subst e; rw [if_pos ⟨rfl, rfl⟩]; exact .inr (.inl ⟨.inl ⟨.inl rfl, rfl, hff _ cn⟩, rfl⟩)
      · subst e
        refine .inr (.inr ⟨fun h => absurd h.1 (by decide), ?_, { s with standard := dset s.standard (cs "domain") (.text (w.lower t)) }, ?_,
          snoc _ (fun k hk _ => by rw [dget_dset, if_neg (Ne.symm hk)]) (fun _ _ => rfl) (by simp [show cs "domain" ≠ cs "max-age" by decide]) (fun h => absurd h c1) (fun h => absurd h c2) (fun _ => by rw [dget_dset, if_pos rfl, cn]; rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) h6 (by exact hrest (by decide))⟩)
        · rintro (⟨_, e, _⟩ | ⟨e, _⟩)
          · cases e
          · exact absurd e (by decide)
        · rw [if_neg (by simp)]
          simp only [if_true, show ¬(cs "domain" = cs "expires") by decide, show ¬(cs "domain" = cs "max-age") by decide, false_and, if_false, show valueAttrs.contains (cs "domain") = true by decide, reduceCtorEq]
  by_cases c4 : K = cs "expires"
  · subst c4
    have hv := hi.expires
    have hf := h.flag
    have h6 : ∀ {P : Prop}, known (cs "expires") = false ∨ cs "expires" = cs "max-age" → P := fun h => absurd h (by decide)
    have same : (match lastOf w ps (cs "max-age") with
      | some v => some (.num (w.now + age w v))
      | none => (firstOf w (ps.filter fun p => p.2 ≠ .missing) (cs "expires")).or (if v = .missing then none else some v)) = dget s.standard (cs "expires") →
        (¬(cs "expires" = cs "max-age" ∧ v = .missing) ∧ ¬((((cs "expires" = cs "domain" ∨ cs "expires" = cs "version" ∨ cs "expires" = cs "path") ∧ v = .missing ∧ ∀ q ∈ ps, norm w q.1 ≠ cs "expires") ∨ (cs "expires" = cs "max-age" ∧ ∃ t, v = .text t ∧ w.toInt t = none))) ∧
        ∃ s', Loop.ok s = .ok s' ∧ Inv w (ps ++ [(k0, v)]) s') := fun e =>
      ⟨fun h => absurd h.1 (by decide), by rintro (⟨e, _⟩ | ⟨e, _⟩) <;> exact absurd e (by decide), s, rfl, snoc s (fun _ _ _ => rfl) (fun _ _ => rfl) (by simp [show cs "expires" ≠ cs "max-age" by decide]) (fun h => absurd h c1) (fun h => absurd h c2) (fun h => absurd h (by decide)) (fun _ => e.symm) (fun h => absurd h (by decide)) h6 (by rw [hrest (by decide)]; rfl)⟩
    by_cases c : (dget s.standard (cs "expires")).isSome
    · rw [if_pos c]; refine .inr (.inr (same ?_)); rw [hv]
      cases e : lastOf w ps (cs "max-age") with
      | some x => rfl
      | none => rw [hv, e] at c; dsimp only at c ⊢; obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 c; rw [hy]; rfl
    · rw [if_neg c, if_neg (by simp [show cs "expires" ≠ cs "domain" by decide]), if_neg (by decide)]
      have cl : lastOf w ps (cs "max-age") = none := by
        cases e : lastOf w ps (cs "max-age") with
        | none => rfl
        | some x => rw [hv, e] at c; exact absurd rfl c
      have cf : firstOf w (ps.filter fun p => p.2 ≠ .missing) (cs "expires") = none := by rw [hv, cl] at c; simpa using c
      have fl : s.maxAgeSet ≠ true := fun h => hf.1 h cl
      dsimp only
      rw [if_neg (fun h => fl h.2)]
      by_cases e : v = .missing
      · rw [if_pos ⟨rfl, e⟩]; refine .inr (.inr (same ?_)); rw [hv, cl]; dsimp only; rw [cf, if_pos e]; rfl
      · rw [if_neg (fun h => e h.2), if_neg (by decide), if_pos (by decide), if_neg (fun h => e h.1)]
        refine .inr (.inr ⟨fun h => absurd h.1 (by decide), by rintro (⟨e, _⟩ | ⟨e, _⟩) <;> exact absurd e (by decide), _, rfl, snoc _ (fun k hk _ => by rw [dget_dset, if_neg (Ne.symm hk)]) (fun _ _ => rfl) (by simp [show cs "expires" ≠ cs "max-age" by decide]) (fun h => absurd h c1) (fun h => absurd h c2) (fun h => absurd h (by decide)) (fun _ => ?_) (fun h => absurd h (by decide)) h6 (by exact hrest (by decide))⟩)
        rw [dget_dset, if_pos rfl, cl]; dsimp only; rw [cf, if_neg e]; rfl
  by_cases c5 : K = cs "max-age"
  · subst c5
    have hn : dget s.standard (cs "max-age") = none := hi.other _ (.inr rfl)
    have done : ∀ n, n = age w v → Inv w (ps ++ [(k0, v)]) { s with maxAgeSet := true, standard := dset s.standard (cs "expires") (.num (w.now + n)) } := fun n e =>
      snoc _ (fun k hk h => by rw [dget_dset, if_neg (Ne.symm (h rfl))]) (fun _ _ => rfl) (by simp) (fun h => absurd h c1) (fun h => absurd h c2) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ => by rw [dget_dset, if_pos rfl, e]) (fun _ => by rw [dget_dset, if_neg (by decide)]; exact hn) (by exact hrest (by decide))
    rw [if_neg (by rw [hn]; simp), if_neg (fun h => absurd h.1 (by decide)), if_neg (by decide)]
    dsimp only
    rw [if_neg (fun h => absurd h.1 (by decide)), if_neg (fun h => absurd h.1 (by decide)), if_pos rfl]
    have nd : ¬(cs "max-age" = cs "domain" ∨ cs "max-age" = cs "version" ∨ cs "max-age" = cs "path") := by decide
    cases v with
    | missing => exact .inl ⟨⟨rfl, rfl⟩, rfl⟩
    | text t =>
      cases e : w.toInt t with
      | none => exact .inr (.inl ⟨.inr ⟨rfl, t, rfl, e⟩, by simp [e]⟩)
      | some n =>
        refine .inr (.inr ⟨by simp, ?_, _, by simp only [e], done n (by simp [age, e])⟩)
        rintro (⟨h, _⟩ | ⟨_, u, h, h2⟩)
        · exact nd h
        · injection h with h; subst h; rw [e] at h2; cases h2
    | num n => exact .inr (.inr ⟨by simp, fun h => h.elim (fun h => nd h.1) (fun ⟨_, u, h, _⟩ => by cases h), _, rfl, done n rfl⟩)
    | yes => exact .inr (.inr ⟨by simp, fun h => h.elim (fun h => nd h.1) (fun ⟨_, u, h, _⟩ => by cases h), _, rfl, done 1 rfl⟩)
  · have kn : known K = false := by
      rw [← Bool.not_eq_true, known_iff]; simp only [c1, c2, c3, c4, c5, or_false, not_false_iff]
    have cv : ¬(valueAttrs.contains K = true) := fun h => by unfold known at kn; rw [h] at kn; cases kn
    have hn := hi.other K (.inl kn)
    rw [if_neg (by rw [hn]; simp), if_neg (fun h => c3 h.1), if_neg c3]
    dsimp only
    rw [if_neg (fun h => c4 h.1), if_neg (fun h => c4 h.1), if_neg c5, if_neg cv]
    exact .inr (.inr ⟨fun h => c5 h.1, fun h => h.elim (fun h => h.1.elim c3 (fun e => c2 (by rcases e with e | e <;> simp [e]))) (fun h => c5 h.1), _, rfl,
      snoc _ (fun _ _ _ => rfl) (fun k hk => by rw [dget_dset, if_neg (Ne.symm hk)]) (by simp [c5]) (fun h => absurd h c1) (fun h => absurd h c2) (fun h => absurd h c3) (fun h => absurd h c4) (fun h => absurd h c5) (fun _ => hn) (by rw [dget_dset, if_pos rfl, kn]; rfl)⟩)

theorem loop_spec (w : Wt) : ∀ (r ps : List (T × Val)) (s : Std), Inv w ps s → (∀ p ∈ r, norm w p.1 = cs "domain" → p.2 = .missing ∨ ∃ t, p.2 = .text t) →
    (∃ pre p post, r = pre ++ p :: post ∧ NoAge w p ∧ (¬∃ a q b, pre = a ++ q :: b ∧ Faulty w (ps ++ a) q) ∧ loop w s r = .raise typeErr) ∨
    (∃ pre p post, r = pre ++ p :: post ∧ Faulty w (ps ++ pre) p ∧ (¬∃ a q b, pre = a ++ q :: b ∧ NoAge w q) ∧ loop w s r = .bad) ∨
    ((¬∃ a q b, r = a ++ q :: b ∧ NoAge w q) ∧ (¬∃ a q b, r = a ++ q :: b ∧ Faulty w (ps ++ a) q) ∧ ∃ s', loop w s r = .ok s' ∧ Inv w (ps ++ r) s')
  | [], ps, s, h, _ => .inr (.inr ⟨by simp, by simp, s, rfl, by simpa using h⟩)
  | p :: r, ps, s, h, hd => by
    rcases step_spec w ps s p h (hd p (by simp)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, s', h3, h4⟩
    · exact .inl ⟨[], p, r, rfl, h1, by simp, by unfold loop; rw [h2]⟩
    · exact .inr (.inl ⟨[], p, r, rfl, by simpa using h1, by simp, by unfold loop; rw [h2]⟩)
    · have hl : loop w s (p :: r) = loop w s' r := by conv => lhs; unfold loop
                                                      rw [h3]
      rw [hl]
      have cons1 : ∀ {l : List (T × Val)} (P : List (T × Val) → T × Val → Prop), (∃ a q b, p :: l = a ++ q :: b ∧ P a q) → P [] p ∨ ∃ a q b, l = a ++ q :: b ∧ P (p :: a) q := by
        rintro l P ⟨a, q, b, e, hP⟩
        cases a with
        | nil => simp at e; exact .inl (e.1 ▸ hP)
        | cons x a => simp at e; obtain ⟨rfl, e⟩ := e; exact .inr ⟨a, q, b, e, hP⟩
      rcases loop_spec w r (ps ++ [p]) s' h4 (fun q hq => hd q (by simp [hq])) with ⟨pre, q, post, rfl, a2, a3, a4⟩ | ⟨pre, q, post, rfl, a2, a3, a4⟩ | ⟨a1, a2, s2, a3, a4⟩
      · refine .inl ⟨p :: pre, q, post, rfl, a2, fun hx => ?_, a4⟩
        rcases cons1 (fun a q => Faulty w (ps ++ a) q) hx with h | h
        · exact h2 (by simpa using h)
        · exact a3 (by simpa using h)
      · refine .inr (.inl ⟨p :: pre, q, post, rfl, by simpa using a2, fun hx => ?_, a4⟩)
        rcases cons1 (fun _ q => NoAge w q) hx with h | h
        · exact h1 h
        · exact a3 h
      · refine .inr (.inr ⟨fun hx => ?_, fun hx => ?_, s2, a3, by simpa using a4⟩)
        · rcases cons1 (fun _ q => NoAge w q) hx with h | h
          · exact h1 h
          · exact a1 h
        · rcases cons1 (fun a q => Faulty w (ps ++ a) q) hx with h | h
          · exact h2 (by simpa using h)
          · exact a2 (by simpa using h)

theorem noAge_not_faulty {w : Wt} {ps : List (T × Val)} {p : T × Val} (h : NoAge w p) : ¬Faulty w ps p := by
  rintro (⟨h1 | h1 | h1, _⟩ | ⟨_, t, h2, _⟩)
  · rw [h.1] at h1; exact absurd h1 (by decide)
  · rw [h.1] at h1; exact absurd h1 (by decide)
  · rw [h.1] at h1; exact absurd h1 (by decide)
  · rw [h.2] at h2; cases h2

theorem inv0 (w : Wt) : Inv w [] ⟨[], [], false⟩ :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl, fun k => by simp [dget, lastOf, firstOf]⟩, by simp [lastOf, firstOf]⟩

theorem norm_spec : NormSpec normTuples := by
  intro w l
  induction l with
  | nil => intro _; exact ⟨by simp, fun _ => ⟨[], .nil, rfl⟩⟩
  | cons c l ih =>
    intro hd
    obtain ⟨⟨name, value⟩, ps⟩ := c
    have ih := ih fun c hc => hd c (by simp [hc])
    have tail : ¬Raises w ps → ∀ r, One w ((name, value), ps) r → normTuples w (((name, value), ps) :: l) = (match r with | none => normTuples w l | some t => (normTuples w l).map fun l => t :: l) →
        ((∃ c ∈ ((name, value), ps) :: l, Raises w c.2) → normTuples w (((name, value), ps) :: l) = .error typeErr) ∧
        ((¬∃ c ∈ ((name, value), ps) :: l, Raises w c.2) → ∃ rs, All2 (One w) (((name, value), ps) :: l) rs ∧ normTuples w (((name, value), ps) :: l) = .ok (rs.filterMap id)) := by
      intro nr r h1 h2
      rw [h2]
      constructor
      · rintro ⟨c, hc, h3⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact absurd h3 nr
        · rw [ih.1 ⟨c, hc, h3⟩]; cases r <;> rfl
      · intro h3
        obtain ⟨rs, h4, h5⟩ := ih.2 fun ⟨c, hc, h⟩ => h3 ⟨c, by simp [hc], h⟩
        exact ⟨r :: rs, .cons h1 h4, by rw [h5]; cases r <;> rfl⟩
    rcases loop_spec w ps [] _ (inv0 w) (hd ((name, value), ps) (by simp)) with ⟨pre, p, post, e, a2, a3, a4⟩ | ⟨pre, p, post, e, a2, a3, a4⟩ | ⟨a1, a2, s2, a3, a4⟩
    · have hR : Raises w ps := ⟨pre, p, post, e, a2, by simpa using a3⟩
      refine ⟨fun _ => by unfold normTuples; rw [a4], fun h => absurd ⟨((name, value), ps), by simp, hR⟩ h⟩
    · refine tail ?_ none (.inl ⟨⟨pre, p, post, e, by simpa using a2⟩, rfl⟩) (by rw [normTuples, a4]; try rfl)
      rintro ⟨pre', p', post', e', b2, b3⟩
      -- the two positions
      rw [e] at e'
      rcases List.append_eq_append_iff.1 e' with ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩
      · cases u with
        | nil => simp at h2; exact noAge_not_faulty b2 (h2.1 ▸ a2)
        | cons x u => simp at h2; exact b3 ⟨pre, p, u, by rw [h1, h2.1], by simpa using a2⟩
      · cases u with
        | nil => simp at h2; exact noAge_not_faulty b2 (h2.1 ▸ a2)
        | cons x u => simp at h2; exact a3 ⟨pre', p', u, by rw [h1, h2.1], b2⟩
    · refine tail ?_ (some (name, value, s2.standard, s2.rest)) (.inr ⟨by simpa using a2, _, _, rfl, by simpa using a4.reads⟩) (by rw [normTuples, a3]; try rfl)
      rintro ⟨pre', p', post', e', b2, _⟩
      exact a1 ⟨pre', p', post', e', b2⟩

end PyLean.CoreLibs.ValMod.Jt
