import PyLean.CoreLibs.ValMod.UqProxy
import PyLean.Ipaddress.Parse4Props
import PyLean.UnicodeObj.Ctype

/-! # `_proxy_bypass_macosx_sysconf` and `proxy_bypass_macosx_sysconf` (`Lib/urllib/request.py:1960-2020`, `:2051-2053`)

`_scproxy._get_proxy_settings()` (`Modules/_scproxy.c:60-126`) gives `None` if the system has no proxy dictionary, else a dict with
the bool `exclude_simple` and, if the system has a list of exceptions, a tuple of texts, with `None` for one that cannot be read. -/

namespace PyLean.CoreLibs.ValMod.Uq.Mac

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.TextLibs.Url (splitport)

structure Settings where
  simple : Bool
  /-- `none`: no key `exceptions`. -/
  exceptions : Option (List (Option T))

/-! ## The body -/

section Body
-- `\d` and `int()`: the value of a decimal digit
variable (dg : Nat → Option Nat)

def isD (c : Nat) : Bool := (dg c).isSome
def run (s : T) : T := s.takeWhile (isD dg)
/-- `(?:\.\d+)*` -/
def more : Nat → T → List T × T
  | n + 1, 46 :: t =>
    if run dg t = [] then ([], 46 :: t)
    else let (ps, r) := more n (t.drop (run dg t).length); (run dg t :: ps, r)
  | _, s => ([], s)
/-- `re.match(r"(\d+(?:\.\d+)*)(/\d+)?", value)`: the pieces of group 1 between its dots, and group 2 without the slash. -/
def lead (s : T) : Option (List T × Option T) :=
  if run dg s = [] then none
  else
    let (ps, r) := more dg s.length (s.drop (run dg s).length)
    let mk := match r with
      | 47 :: t => if run dg t = [] then none else some (run dg t)
      | _ => none
    some (run dg s :: ps, mk)

/-- The number that digits write. -/
def num (d : T) : Nat := d.foldl (fun a c => 10 * a + (dg c).getD 0) 0
def tooLong (n : Nat) : PyExc := .valueError
  s!"Exceeds the limit (4300 digits) for integer string conversion: value has {n} digits; use sys.set_int_max_str_digits() to increase the limit"
def pint (d : T) : Py Nat := if 4300 < d.length then .error (tooLong d.length) else .ok (num dg d)
def pints : List T → Py (List Nat)
  | [] => .ok []
  | d :: ds => do let v ← pint dg d; let vs ← pints ds; return v :: vs

/-- `ip2num`, `:1978-1983`. -/
def ip2num (ps : List T) : Py Nat := do
  let parts ← pints dg ps
  let parts := if parts.length ≠ 4 then (parts ++ [0, 0, 0, 0]).take 4 else parts
  return ((parts.getD 0 0 <<< 24 ||| parts.getD 1 0 <<< 16) ||| parts.getD 2 0 <<< 8) ||| parts.getD 3 0

/-- `int(IPv4Address(hostonly))`, `none` for the `AddressValueError`; a character that is not ASCII always gives it. -/
def v4 (h : T) : Option Nat :=
  if h.all (· < 128) then (Ipaddress.ipv4Init (.str (h.map Char.ofNat))).toOption else none

/-- `mask` before the check, `:2003-2007`. -/
def maskOf (ps : List T) : Option T → Py Nat
  | none => .ok (8 * ps.length)
  | some m => pint dg m
/-- `:2002-2015` for an entry that starts with a number, and an address. -/
def net (ps : List T) (mk : Option T) (ip : Nat) : Py Bool := do
  let base ← ip2num dg ps
  let mask ← maskOf dg ps mk
  if mask > 32 then return false
  return ip >>> (32 - mask) == base >>> (32 - mask)

/-- One pass of the loop (`:1996-2018`): `true` is `return True`, `false` the next pass. -/
def one (fm : T → T → Py Bool) (host : T) (ip : Option Nat) (value : Option T) : Py Bool :=
  match value with
  | none => .ok false
  | some value =>
    if value = [] then .ok false
    else match lead dg value, ip with
      | some (ps, mk), some ip => net dg ps mk ip
      | _, _ => fm host value

def loop (fm : T → T → Py Bool) (host : T) (ip : Option Nat) : List (Option T) → Py Bool
  | [] => .ok false
  | v :: vs => do if ← one dg fm host ip v then return true else loop fm host ip vs

def bypass (fm : T → T → Py Bool) (host : T) (s : Option Settings) : Py Bool :=
  let hostonly := (splitport host).1
  match s with
  | none => if 46 ∉ host then .error (.typeError "'NoneType' object is not subscriptable")
    else .error (.named "AttributeError" "'NoneType' object has no attribute 'get'")
  | some s =>
    if 46 ∉ host ∧ s.simple = true then .ok true
    else loop dg fm host (v4 hostonly) (s.exceptions.getD [])

/-- `proxy_bypass_macosx_sysconf(host)`; `settings` is what `_get_proxy_settings()` gives or raises. -/
def sysconf (settings : Py (Option Settings)) (fm : T → T → Py Bool) (host : T) : Py Bool := do
  let s ← settings
  bypass dg fm host s
end Body

/-! ## The statement -/

section Spec
variable (dg : Nat → Option Nat)

/-- One digit or more. -/
def Num (d : T) : Prop := d ≠ [] ∧ ∀ c ∈ d, isD dg c = true
/-- `s` starts with a digit. -/
def D0 (s : T) : Prop := ∃ c t, s = c :: t ∧ isD dg c = true

/-- `value` starts with the numbers `ps` with dots between them, then has `/mk` or not, and none of it goes on in the rest. -/
def Lead (value : T) (ps : List T) (mk : Option T) : Prop :=
  ∃ p qs rest, ps = p :: qs ∧ (∀ d ∈ ps, Num dg d) ∧ ¬D0 dg rest ∧
    match mk with
    | some m => Num dg m ∧ value = p ++ (qs.flatMap (46 :: ·) ++ 47 :: (m ++ rest))
    | none => value = p ++ (qs.flatMap (46 :: ·) ++ rest) ∧ (∀ t, rest = 46 :: t → ¬D0 dg t) ∧ ∀ t, rest = 47 :: t → ¬D0 dg t

/-- Bit `i` of the address with the numbers `vs` at its bytes, from the left; the bits of a number over 255 run into the bytes before it. -/
def AddrBit (vs : List Nat) (i : Nat) : Prop := ∃ k v, k < 4 ∧ vs[k]? = some v ∧ 8 * (3 - k) ≤ i ∧ v.testBit (i - 8 * (3 - k)) = true

/-- What an entry says about a host: yes, no, or an exception. -/
def Says (fm : T → T → Py Bool) (host h : T) (value : Option T) (r : Py Bool) : Prop :=
  match value with
  | none => r = .ok false
  | some value =>
    (value = [] → r = .ok false) ∧
    (value ≠ [] → (¬D0 dg value ∨ ∀ n, n < 2 ^ 32 → h ≠ (Ipaddress.ipv4Str n).map Char.toNat) → r = fm host value) ∧
    ∀ n ps mk, n < 2 ^ 32 → h = (Ipaddress.ipv4Str n).map Char.toNat → Lead dg value ps mk →
      (∀ a d b, ps ++ mk.toList = a ++ d :: b → (∀ x ∈ a, x.length ≤ 4300) → 4300 < d.length → r = .error (tooLong d.length)) ∧
      ((∀ x ∈ ps ++ mk.toList, x.length ≤ 4300) → ∃ b, r = .ok b ∧
        let w := match mk with | some m => num dg m | none => 8 * ps.length
        (b = true ↔ w ≤ 32 ∧ ∀ i, 32 - w ≤ i → (n.testBit i = true ↔ AddrBit (ps.map (num dg)) i)))

/-- The first entry that says something else than no has the word; else it is no. -/
def FirstOf (P : Option T → Py Bool → Prop) (l : List (Option T)) (r : Py Bool) : Prop :=
  ((∀ v ∈ l, P v (.ok false)) ∧ r = .ok false) ∨
    ∃ a v b, l = a ++ v :: b ∧ (∀ x ∈ a, P x (.ok false)) ∧ P v r ∧ r ≠ .ok false

def SysSpec (F : Py (Option Settings) → (T → T → Py Bool) → T → Py Bool) : Prop := ∀ fm host h, NoPort host h →
  (∀ e, F (.error e) fm host = .error e) ∧
  (46 ∉ host → F (.ok none) fm host = .error (.typeError "'NoneType' object is not subscriptable")) ∧
  (46 ∈ host → F (.ok none) fm host = .error (.named "AttributeError" "'NoneType' object has no attribute 'get'")) ∧
  ∀ s : Settings, (46 ∉ host → s.simple = true → F (.ok (some s)) fm host = .ok true) ∧
    ((46 ∈ host ∨ s.simple = false) → FirstOf (Says dg fm host h) (s.exceptions.getD []) (F (.ok (some s)) fm host))
end Spec

/-! ## Proof -/

section Proof
variable {dg : Nat → Option Nat}

theorem run_of {d r : T} (h1 : ∀ c ∈ d, isD dg c = true) (h2 : ¬D0 dg r) : run dg (d ++ r) = d := by
  unfold run
  induction d with
  | nil => cases r with
    | nil => rfl
    | cons c t => simp only [List.nil_append, List.takeWhile_cons]; rw [if_neg fun h => h2 ⟨c, t, rfl, h⟩]
  | cons c d ih =>
    simp only [List.cons_append, List.takeWhile_cons, h1 c (List.mem_cons_self ..), if_true]
    rw [ih fun x hx => h1 x (List.mem_cons_of_mem _ hx)]

theorem run_spec (s : T) : ∃ r, s = run dg s ++ r ∧ s.drop (run dg s).length = r ∧ ¬D0 dg r ∧ ∀ c ∈ run dg s, isD dg c = true := by
  induction s with
  | nil => exact ⟨[], rfl, rfl, (fun ⟨_, _, h, _⟩ => by cases h), by simp [run]⟩
  | cons c t ih =>
    by_cases h : isD dg c = true
    · obtain ⟨r, h1, h2, h3, h4⟩ := ih
      have e : run dg (c :: t) = c :: run dg t := by simp [run, List.takeWhile_cons, h]
      rw [e]
      refine ⟨r, by rw [List.cons_append, ← h1], by simpa using h2, h3, ?_⟩
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exact h; exact h4 x hx
    · have e : run dg (c :: t) = [] := by simp [run, List.takeWhile_cons, h]
      rw [e]
      exact ⟨c :: t, rfl, rfl, fun ⟨a, b, h1, h2⟩ => by cases h1; exact h h2, by simp⟩

theorem run_nil {s : T} : run dg s = [] ↔ ¬D0 dg s := by
  cases s with
  | nil => simp [run, D0]
  | cons c t => by_cases h : isD dg c = true <;> simp [run, D0, List.takeWhile_cons, h]

/-- The rest does not go on with a dot and a digit. -/
def Stop (dg : Nat → Option Nat) (r : T) : Prop := ¬D0 dg r ∧ ∀ t, r = 46 :: t → ¬D0 dg t

theorem flat_D0 (h46 : isD dg 46 = false) {qs : List T} {r : T} (hr : ¬D0 dg r) : ¬D0 dg (qs.flatMap (46 :: ·) ++ r) := by
  cases qs with
  | nil => simpa using hr
  | cons q qs => rintro ⟨c, t, h, h2⟩; simp at h; rw [← h.1, h46] at h2; cases h2

theorem more_of (h46 : isD dg 46 = false) : ∀ (qs : List T) (n : Nat) (r : T), (∀ d ∈ qs, Num dg d) → Stop dg r → qs.length ≤ n →
    more dg n (qs.flatMap (46 :: ·) ++ r) = (qs, r)
  | [], n, r, _, h2, _ => by
    simp only [List.flatMap_nil, List.nil_append]
    unfold more
    split
    · rename_i t
      rw [if_pos (run_nil.2 (h2.2 _ rfl))]
    · rfl
  | q :: qs, 0, r, _, _, h3 => by simp at h3
  | q :: qs, n + 1, r, h1, h2, h3 => by
    have hq := h1 q (List.mem_cons_self ..)
    have e : (q :: qs).flatMap (46 :: ·) ++ r = 46 :: (q ++ (qs.flatMap (46 :: ·) ++ r)) := by simp
    have hr := run_of hq.2 (flat_D0 h46 (qs := qs) h2.1)
    rw [e]
    simp only [more, hr, if_neg hq.1, List.drop_left]
    rw [more_of h46 qs n r (fun d hd => h1 d (List.mem_cons_of_mem _ hd)) h2 (by simpa using h3)]

theorem more_ok : ∀ (n : Nat) (s : T), s.length ≤ n → ¬D0 dg s → ∃ qs r, more dg n s = (qs, r) ∧ s = qs.flatMap (46 :: ·) ++ r ∧
    (∀ d ∈ qs, Num dg d) ∧ Stop dg r
  | 0, s, h, _ => by
    have : s = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact ⟨[], [], rfl, rfl, by simp, (fun ⟨_, _, h, _⟩ => by cases h), by simp⟩
  | n + 1, s, h, h0 => by
    unfold more
    split
    · rename_i m t hm
      cases hm
      by_cases hr : run dg t = []
      · rw [if_pos hr]
        exact ⟨[], _, rfl, rfl, by simp, h0, fun t' e => by cases e; exact run_nil.1 hr⟩
      · rw [if_neg hr]
        obtain ⟨r, h1, h2, h3, h4⟩ := run_spec (dg := dg) t
        rw [h2]
        have hl := congrArg List.length h1
        simp only [List.length_append, List.length_cons] at hl h
        obtain ⟨qs, r', e1, e2, e3, e4⟩ := more_ok n r (by omega) h3
        rw [e1]
        refine ⟨_, _, rfl, ?_, ?_, e4⟩
        · simp only [List.flatMap_cons, List.cons_append, List.append_assoc, ← e2, ← h1]
        · intro d hd; rcases List.mem_cons.1 hd with rfl | hd; exact ⟨hr, h4⟩; exact e3 d hd
    · rename_i hx
      exact ⟨[], _, rfl, rfl, by simp, h0, fun t e => absurd e (by intro e; exact hx n t rfl e)⟩

theorem len_flat {qs : List T} : qs.length ≤ (qs.flatMap (46 :: ·)).length := by
  induction qs with
  | nil => simp
  | cons q qs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

theorem lead_iff (h46 : isD dg 46 = false) (h47 : isD dg 47 = false) (s : T) (ps : List T) (mk : Option T) :
    lead dg s = some (ps, mk) ↔ Lead dg s ps mk := by
  constructor
  · intro h
    unfold lead at h
    split at h
    · cases h
    · rename_i hr
      obtain ⟨r, h1, h2, h3, h4⟩ := run_spec (dg := dg) s
      rw [h2] at h
      have hl := congrArg List.length h1
      simp only [List.length_append] at hl
      obtain ⟨qs, r', e1, e2, e3, e4⟩ := more_ok s.length r (by omega) h3
      rw [e1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have hall : ∀ d ∈ run dg s :: qs, Num dg d := by
        intro d hd; rcases List.mem_cons.1 hd with rfl | hd; exact ⟨hr, h4⟩; exact e3 d hd
      split at h
      · rename_i t
        split at h
        · rename_i ht
          subst h
          refine ⟨_, _, 47 :: t, rfl, hall, e4.1, by rw [← e2]; exact h1, e4.2, fun t' e => by cases e; exact run_nil.1 ht⟩
        · rename_i ht
          subst h
          obtain ⟨u, k1, k2, k3, k4⟩ := run_spec (dg := dg) t
          refine ⟨_, _, u, rfl, hall, k3, ⟨ht, k4⟩, ?_⟩
          rw [← k1, ← e2]; exact h1
      · rename_i hx
        subst h
        exact ⟨_, _, r', rfl, hall, e4.1, by rw [← e2]; exact h1, e4.2, fun t e => absurd e (hx t)⟩
  · rintro ⟨p, qs, rest, rfl, h1, h2, h3⟩
    have hp := h1 p (List.mem_cons_self ..)
    have hqs : ∀ d ∈ qs, Num dg d := fun d hd => h1 d (List.mem_cons_of_mem _ hd)
    have key : ∀ r, Stop dg r → s = p ++ (qs.flatMap (46 :: ·) ++ r) → run dg s = p ∧
        more dg s.length (s.drop p.length) = (qs, r) := by
      intro r hr e
      subst e
      refine ⟨run_of hp.2 (flat_D0 h46 hr.1), ?_⟩
      rw [List.drop_left]
      apply more_of h46 _ _ _ hqs hr
      have := len_flat (qs := qs)
      simp only [List.length_append]; omega
    unfold lead
    cases mk with
    | none =>
      obtain ⟨e, h4, h5⟩ := h3
      obtain ⟨k1, k2⟩ := key rest ⟨h2, h4⟩ e
      rw [k1, if_neg hp.1, k2]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      split
      · rename_i t; rw [if_pos (run_nil.2 (h5 t rfl))]
      · rfl
    | some m =>
      obtain ⟨hm, e⟩ := h3
      have hs : Stop dg (47 :: (m ++ rest)) :=
        ⟨(fun ⟨c, t, h, h'⟩ => by cases h; rw [h47] at h'; cases h'), fun t h => by cases h⟩
      obtain ⟨k1, k2⟩ := key _ hs e
      rw [k1, if_neg hp.1, k2]
      simp only [run_of hm.2 h2, if_neg hm.1]

theorem lead_none (s : T) : lead dg s = none ↔ ¬D0 dg s := by
  rw [← run_nil]; unfold lead
  by_cases h : run dg s = [] <;> simp [h]

theorem mem_join {c sep : Char} : ∀ ps : List (List Char), c ∈ Ipaddress.joinOn1 sep ps → c = sep ∨ ∃ p ∈ ps, c ∈ p
  | [], h => by simp [Ipaddress.joinOn1] at h
  | [p], h => .inr ⟨p, by simp, by simpa [Ipaddress.joinOn1] using h⟩
  | p :: q :: ps, h => by
    simp only [Ipaddress.joinOn1, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact .inr ⟨p, by simp, h⟩
    · exact .inl h
    · rcases mem_join (q :: ps) h with h | ⟨x, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨x, List.mem_cons_of_mem _ h1, h2⟩

theorem v4_ascii (n : Nat) : ((Ipaddress.ipv4Str n).map Char.toNat).all (· < 128) = true := by
  simp only [List.all_map, List.all_eq_true, Function.comp, decide_eq_true_eq]
  intro c hc
  rcases mem_join _ hc with rfl | ⟨p, h1, h2⟩
  · decide
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h1
    have hb : b < 256 := by simp only [Ipaddress.toBytes4, List.mem_cons, List.not_mem_nil, or_false] at hb; omega
    have := List.all_eq_true.1 (Ipaddress.octet_repr b hb).2.1 c h2
    simp only [Ipaddress.isDigitC, Bool.and_eq_true, decide_eq_true_eq] at this
    omega

theorem v4_iff (h : T) (n : Nat) : v4 h = some n ↔ n < 2 ^ 32 ∧ h = (Ipaddress.ipv4Str n).map Char.toNat := by
  constructor
  · intro e
    unfold v4 at e
    split at e
    · rename_i ha
      cases hx : Ipaddress.ipv4Init (.str (h.map Char.ofNat)) with
      | error x => rw [hx] at e; cases e
      | ok m =>
        rw [hx] at e; cases e
        obtain ⟨h1, h2⟩ := Ipaddress.v4Canonical_proven _ _ hx
        refine ⟨h1, ?_⟩
        rw [h2, List.map_map]
        have : ∀ c ∈ h, (Char.toNat ∘ Char.ofNat) c = c := by
          intro c hc
          have hc := List.all_eq_true.1 ha c hc
          simp only [decide_eq_true_eq] at hc
          have : ∀ c : Nat, c < 128 → (Char.ofNat c).toNat = c := by decide
          exact this c hc
        rw [List.map_congr_left this]; simp
    · cases e
  · rintro ⟨h1, rfl⟩
    have hx := Ipaddress.v4RoundTrip_proven n h1
    have ha : ((Ipaddress.ipv4Str n).map Char.toNat).all (· < 128) = true := v4_ascii n
    unfold v4
    rw [if_pos ha, List.map_map]
    have : (Char.ofNat ∘ Char.toNat) = id := by funext c; simp
    rw [this, List.map_id, hx]; rfl

theorem pints_err {d : T} (hd : 4300 < d.length) : ∀ (a b : List T), (∀ x ∈ a, x.length ≤ 4300) →
    pints dg (a ++ d :: b) = .error (tooLong d.length)
  | [], b, _ => by simp only [List.nil_append, pints, pint, if_pos hd]; rfl
  | x :: a, b, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := pints_err hd a b fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.cons_append, pints, pint, if_neg (Nat.not_lt.2 hx), ih]; rfl

theorem pints_ok : ∀ ps : List T, (∀ x ∈ ps, x.length ≤ 4300) → pints dg ps = .ok (ps.map (num dg))
  | [], _ => rfl
  | x :: a, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := pints_ok a fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, pints, pint, if_neg (Nat.not_lt.2 hx), ih]; rfl

theorem first_long : ∀ l : List T, (∀ x ∈ l, x.length ≤ 4300) ∨
    ∃ a d b, l = a ++ d :: b ∧ (∀ x ∈ a, x.length ≤ 4300) ∧ 4300 < d.length
  | [] => .inl (by simp)
  | x :: l => by
    by_cases hx : x.length ≤ 4300
    · rcases first_long l with h | ⟨a, d, b, rfl, h1, h2⟩
      · exact .inl fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; exact hx; exact h y hy
      · refine .inr ⟨x :: a, d, b, rfl, fun y hy => ?_, h2⟩
        rcases List.mem_cons.1 hy with rfl | hy; exact hx; exact h1 y hy
    · exact .inr ⟨[], x, l, rfl, by simp, by omega⟩

def base4 (vs : List Nat) : Nat := ((vs.getD 0 0 <<< 24 ||| vs.getD 1 0 <<< 16) ||| vs.getD 2 0 <<< 8) ||| vs.getD 3 0

theorem base4_bit (vs : List Nat) (i : Nat) : (base4 vs).testBit i = true ↔ AddrBit vs i := by
  have hg : ∀ k j, (vs.getD k 0).testBit j = true ↔ ∃ v, vs[k]? = some v ∧ v.testBit j = true := by
    intro k j
    rw [List.getD_eq_getElem?_getD]
    cases vs[k]? <;> simp
  simp only [base4, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hg]
  constructor
  · rintro (((⟨h, v, h1, h2⟩ | ⟨h, v, h1, h2⟩) | ⟨h, v, h1, h2⟩) | ⟨v, h1, h2⟩)
    · exact ⟨0, v, by omega, h1, h, h2⟩
    · exact ⟨1, v, by omega, h1, h, h2⟩
    · exact ⟨2, v, by omega, h1, h, h2⟩
    · exact ⟨3, v, by omega, h1, by omega, h2⟩
  · rintro ⟨k, v, hk, h1, h, h2⟩
    match k, hk with
    | 0, _ => exact .inl (.inl (.inl ⟨h, v, h1, h2⟩))
    | 1, _ => exact .inl (.inl (.inr ⟨h, v, h1, h2⟩))
    | 2, _ => exact .inl (.inr ⟨h, v, h1, h2⟩)
    | 3, _ => exact .inr ⟨v, h1, h2⟩

theorem base4_pad (vs : List Nat) : base4 (if vs.length ≠ 4 then (vs ++ [0, 0, 0, 0]).take 4 else vs) = base4 vs := by
  split
  · unfold base4
    match vs with
    | [] => rfl
    | [_] => rfl
    | [_, _] => rfl
    | [_, _, _] => rfl
    | a :: b :: c :: d :: _ => rfl
  · rfl

theorem shift_iff (n b w : Nat) : (n >>> w == b >>> w) = true ↔ ∀ i, w ≤ i → (n.testBit i = true ↔ b.testBit i = true) := by
  rw [beq_iff_eq]
  constructor
  · intro h i hi
    have := congrArg (·.testBit (i - w)) h
    simp only [Nat.testBit_shiftRight, show w + (i - w) = i by omega] at this
    rw [this]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_shiftRight]
    exact Bool.eq_iff_iff.2 (h _ (by omega))

theorem says_iff (h46 : isD dg 46 = false) (h47 : isD dg 47 = false) (fm : T → T → Py Bool) (host h : T) (v : Option T) (r : Py Bool) :
    Says dg fm host h v r ↔ r = one dg fm host (v4 h) v := by
  match v with
  | none => simp [Says, one]
  | some [] =>
    simp only [Says, one, if_true, true_implies, ne_eq, not_true_eq_false, false_implies, true_and, and_iff_left_iff_imp]
    rintro _ n ps mk _ _ hl
    have := (lead_iff h46 h47 _ _ _).2 hl
    simp [lead, run] at this
  | some (c :: s) =>
    have hne : c :: s ≠ [] := by simp
    simp only [Says, hne, false_implies, true_and, ne_eq, not_false_eq_true, true_implies]
    simp only [one, hne, if_false]
    cases hl : lead dg (c :: s) with
    | none =>
      have h0 := (lead_none _).1 hl
      constructor
      · intro H; exact H.1 (.inl h0)
      · intro H; refine ⟨fun _ => H, fun n ps mk _ _ hL => ?_⟩
        rw [(lead_iff h46 h47 _ _ _).2 hL] at hl; cases hl
    | some pm =>
      obtain ⟨ps, mk⟩ := pm
      cases hv : v4 h with
      | none =>
        have h0 : ∀ n, n < 2 ^ 32 → h ≠ (Ipaddress.ipv4Str n).map Char.toNat := fun n h1 h2 => by
          rw [(v4_iff h n).2 ⟨h1, h2⟩] at hv; cases hv
        exact ⟨fun H => H.1 (.inr h0), fun H => ⟨fun _ => H, fun n _ _ h1 h2 => absurd h2 (h0 n h1)⟩⟩
      | some n =>
        obtain ⟨hn1, hn2⟩ := (v4_iff h n).1 hv
        have hL := (lead_iff h46 h47 _ _ _).1 hl
        have hnn : ¬(¬D0 dg (c :: s) ∨ ∀ n, n < 2 ^ 32 → h ≠ (Ipaddress.ipv4Str n).map Char.toNat) := by
          rintro (h0 | h0)
          · rw [(lead_none _).2 h0] at hl; cases hl
          · exact h0 n hn1 hn2
        -- the value of the pass
        have E1 : ∀ a d b, ps ++ mk.toList = a ++ d :: b → (∀ x ∈ a, x.length ≤ 4300) → 4300 < d.length →
            net dg ps mk n = .error (tooLong d.length) := by
          intro a d b e h1 h2
          rcases List.append_eq_append_iff.1 e with ⟨a', e1, e2⟩ | ⟨b', e1, e2⟩
          · -- the long one is the mask
            cases mk with
            | none =>
              simp at e2
            | some m =>
              have : a' = [] ∧ m = d := by
                cases a' with
                | nil => simp at e2; exact ⟨rfl, e2.1⟩
                | cons x a' => simp at e2
              obtain ⟨rfl, rfl⟩ := this
              have hp : ∀ x ∈ ps, x.length ≤ 4300 := fun x hx => h1 x (by rw [e1]; simp [hx])
              simp only [net, maskOf, ip2num, pints_ok ps hp, pint, if_pos h2]; rfl
          · cases b' with
            | nil =>
              simp only [List.append_nil] at e1
              subst e1
              cases mk with
              | none => simp at e2
              | some m =>
                simp at e2
                obtain ⟨rfl, _⟩ := e2
                simp only [net, maskOf, ip2num, pints_ok ps h1, pint, if_pos h2]; rfl
            | cons x b' =>
              simp only [List.cons_append, List.cons.injEq] at e2
              obtain ⟨rfl, _⟩ := e2
              rw [e1]
              simp only [net, ip2num, pints_err h2 a b' h1]; rfl
        have E2 : (∀ x ∈ ps ++ mk.toList, x.length ≤ 4300) →
            net dg ps mk n =
              .ok (decide ((match mk with | some m => num dg m | none => 8 * ps.length) ≤ 32) &&
                (n >>> (32 - match mk with | some m => num dg m | none => 8 * ps.length) ==
                  base4 (ps.map (num dg)) >>> (32 - match mk with | some m => num dg m | none => 8 * ps.length))) := by
          intro H
          have hp : ∀ x ∈ ps, x.length ≤ 4300 := fun x hx => H x (by simp [hx])
          have hb : ip2num dg ps = .ok (base4 (ps.map (num dg))) := by
            simp only [ip2num, pints_ok ps hp]
            exact congrArg Except.ok (base4_pad _)
          have hm : maskOf dg ps mk =
              .ok (match mk with | some m => num dg m | none => 8 * ps.length) := by
            cases mk with
            | none => rfl
            | some m => simp only [maskOf, pint, if_neg (Nat.not_lt.2 (H m (by simp)))]
          simp only [net, hb, hm, bind, Except.bind]
          generalize (match mk with | some m => num dg m | none => 8 * ps.length) = w
          by_cases hw : w > 32
          · simp [hw, Nat.not_le.2 hw, pure, Except.pure]
          · simp [hw, Nat.not_lt.1 hw, pure, Except.pure]
        dsimp only at E1 E2 ⊢
        constructor
        · rintro ⟨_, H⟩
          obtain ⟨H1, H2⟩ := H n ps mk hn1 hn2 hL
          rcases first_long (ps ++ mk.toList) with hs | ⟨a, d, b, e, h1, h2⟩
          · obtain ⟨b, rfl, hb⟩ := H2 hs
            rw [E2 hs]
            congr 1
            rw [Bool.eq_iff_iff, hb, Bool.and_eq_true, decide_eq_true_eq, shift_iff]
            simp only [base4_bit]
          · rw [H1 a d b e h1 h2, E1 a d b e h1 h2]
        · intro H
          refine ⟨fun h0 => absurd h0 hnn, fun n' ps' mk' h1 h2 hL' => ?_⟩
          have e := (v4_iff h n').2 ⟨h1, h2⟩
          rw [hv] at e; cases e
          have e := (lead_iff h46 h47 _ _ _).2 hL'
          rw [hl] at e; cases e
          refine ⟨fun a d b e h1 h2 => H.trans (E1 a d b e h1 h2), fun hs => ⟨_, H.trans (E2 hs), ?_⟩⟩
          rw [Bool.and_eq_true, decide_eq_true_eq, shift_iff]
          simp only [base4_bit]

theorem loop_iff {P : Option T → Py Bool → Prop} {fm : T → T → Py Bool} {host : T} {ip : Option Nat}
    (hP : ∀ v r, P v r ↔ r = one dg fm host ip v) : ∀ (l : List (Option T)) (r : Py Bool), FirstOf P l r ↔ r = loop dg fm host ip l
  | [], r => by simp [FirstOf, loop]
  | v :: l, r => by
    have ih := loop_iff hP l
    by_cases h : one dg fm host ip v = .ok false
    · have e : loop dg fm host ip (v :: l) = loop dg fm host ip l := by simp only [loop, h]; rfl
      rw [e, ← ih]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨a, x, b, h1, h2, h3, h4⟩)
        · exact .inl ⟨fun y hy => h1 y (List.mem_cons_of_mem _ hy), h2⟩
        · cases a with
          | nil => simp at h1; rw [← h1.1, hP, h] at h3; exact absurd h3 h4
          | cons y a => simp at h1; exact .inr ⟨a, x, b, h1.2, fun z hz => h2 z (List.mem_cons_of_mem _ hz), h3, h4⟩
      · have hv : P v (.ok false) := (hP _ _).2 h.symm
        rintro (⟨h1, h2⟩ | ⟨a, x, b, rfl, h2, h3, h4⟩)
        · exact .inl ⟨fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; exact hv; exact h1 y hy, h2⟩
        · exact .inr ⟨v :: a, x, b, rfl, fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; exact hv; exact h2 y hy, h3, h4⟩
    · have e : loop dg fm host ip (v :: l) = one dg fm host ip v := by
        simp only [loop]
        cases h1 : one dg fm host ip v with
        | error e => rfl
        | ok b => cases b; exact absurd h1 h; rfl
      rw [e]
      constructor
      · rintro (⟨h1, _⟩ | ⟨a, x, b, h1, h2, h3, h4⟩)
        · exact absurd ((hP _ _).1 (h1 v (List.mem_cons_self ..))).symm h
        · cases a with
          | nil => simp at h1; rw [h1.1]; exact (hP _ _).1 h3
          | cons y a => simp at h1; exact absurd ((hP _ _).1 (h2 v (by simp [h1.1]))).symm h
      · rintro rfl
        exact .inr ⟨[], v, l, rfl, by simp, (hP _ _).2 rfl, h⟩

theorem sys_spec (h46 : isD dg 46 = false) (h47 : isD dg 47 = false) : SysSpec dg (sysconf dg) := by
  intro fm host h hh
  rw [noPort_iff] at hh; subst hh
  refine ⟨fun e => rfl, fun h => ?_, fun h => ?_, fun s => ⟨fun h1 h2 => ?_, fun h1 => ?_⟩⟩
  · simp only [sysconf, bind, Except.bind, bypass, if_pos h]
  · simp only [sysconf, bind, Except.bind, bypass, h, not_true_eq_false, if_false]
  · simp only [sysconf, bind, Except.bind, bypass, h1, h2, not_false_eq_true, and_self, if_true]
  · rw [loop_iff (says_iff h46 h47 fm host _)]
    have : ¬(46 ∉ host ∧ s.simple = true) := by rintro ⟨a, b⟩; rcases h1 with h | h; exact a h; rw [h] at b; cases b
    simp only [sysconf, bind, Except.bind, bypass, if_neg this]

/-- The statement fixes the function. -/
theorem sys_unique (h46 : isD dg 46 = false) (h47 : isD dg 47 = false) {F : Py (Option Settings) → (T → T → Py Bool) → T → Py Bool}
    (hF : SysSpec dg F) (s : Py (Option Settings)) (fm : T → T → Py Bool) (host : T) : F s fm host = sysconf dg s fm host := by
  have hp := (noPort_iff host _).2 rfl
  obtain ⟨a1, a2, a3, a4⟩ := hF fm host _ hp
  obtain ⟨b1, b2, b3, b4⟩ := sys_spec h46 h47 fm host _ hp
  match s with
  | .error e => rw [a1, b1]
  | .ok none => by_cases h : 46 ∈ host; rw [a3 h, b3 h]; rw [a2 h, b2 h]
  | .ok (some s) =>
    by_cases h : 46 ∉ host ∧ s.simple = true
    · rw [(a4 s).1 h.1 h.2, (b4 s).1 h.1 h.2]
    · have h : 46 ∈ host ∨ s.simple = false := by
        by_cases h1 : 46 ∈ host
        · exact .inl h1
        · exact .inr (by cases h2 : s.simple; rfl; exact absurd ⟨h1, h2⟩ h)
      have x := (a4 s).2 h; have y := (b4 s).2 h
      rw [loop_iff (says_iff h46 h47 fm host _)] at x y
      rw [x, y]

end Proof

/-! ## The closed statement: the decimal digits of Unicode -/

def uniDig (c : Nat) : Option Nat := if 0 ≤ UnicodeObj.toDecimalDigit c then some (UnicodeObj.toDecimalDigit c).toNat else none
def MacBypass : Prop := SysSpec uniDig (sysconf uniDig)
theorem macBypass_proven : MacBypass := sys_spec (by decide +kernel) (by decide +kernel)

/-! ## Wrong functions -/

namespace Wrong
def ascii (c : Nat) : Option Nat := if 48 ≤ c ∧ c ≤ 57 then some (c - 48) else none
abbrev F := Py (Option Settings) → (T → T → Py Bool) → T → Py Bool
def eqm (a b : T) : Py Bool := .ok (a == b)
def sett (simple : Bool) (l : List String) : Py (Option Settings) := .ok (some ⟨simple, some (l.map fun s => some (cs s))⟩)

theorem no (f : F) (simple : Bool) (l : List String) (host : String)
    (h : (f (sett simple l) eqm (cs host)).toOption ≠ (sysconf ascii (sett simple l) eqm (cs host)).toOption) : ¬SysSpec ascii f :=
  fun hF => h (congrArg _ (sys_unique (by decide) (by decide) hF _ _ _))

def wloop (g : Option T → Py Bool) : List (Option T) → Py Bool
  | [] => .ok false
  | v :: vs => match g v with
    | .ok true => .ok true
    | .ok false => wloop g vs
    | .error e => .error e
/-- The function with another pass. -/
def withOne (g : T → Option Nat → Option T → Py Bool) : F := fun s fm host =>
  match s with
  | .ok (some s) => if 46 ∉ host ∧ s.simple = true then .ok true else wloop (g host (v4 (splitport host).1)) (s.exceptions.getD [])
  | s => sysconf ascii s fm host

/-- Without a mask the entry is a whole address: `10.1` is `10.1.0.0/32`. -/
def full : F := withOne fun host ip v => match v.bind (lead ascii), ip with
  | some (ps, none), some n => do return n == (← ip2num ascii ps)
  | _, _ => one ascii eqm host ip v
/-- A mask over 32 is 32. -/
def clamp : F := withOne fun host ip v => match v.bind (lead ascii), ip with
  | some (ps, some m), some n => do let b ← ip2num ascii ps; return n >>> (32 - num ascii m) == b >>> (32 - num ascii m)
  | _, _ => one ascii eqm host ip v
/-- An address entry that does not hold is also compared as a pattern. -/
def both : F := fun s fm host => withOne (fun host ip v => match one ascii fm host ip v, v with
  | .ok false, some (c :: v) => fm host (c :: v)
  | r, _ => r) s fm host
/-- The pattern gets the host without its port. -/
def noport : F := withOne fun host ip v => one ascii eqm (splitport host).1 ip v
/-- The address with its port is no address. -/
def port : F := withOne fun host _ v => one ascii eqm host (v4 host) v
/-- The host is looked at for a dot, the settings are not. -/
def simpleAlways : F := fun s fm host => if 46 ∉ host then .ok true else sysconf ascii s fm host
/-- The end of the settings at an empty entry. -/
def stop : F := fun s fm host => do match ← s with
  | none => sysconf ascii (.ok none) fm host
  | some s => sysconf ascii (.ok (some { s with exceptions := s.exceptions.map (·.takeWhile (fun v => v ≠ some [] ∧ v ≠ none)) })) fm host
/-- Always the first entry only. -/
def first : F := fun s fm host => do match ← s with
  | none => sysconf ascii (.ok none) fm host
  | some s => sysconf ascii (.ok (some { s with exceptions := s.exceptions.map (·.take 1) })) fm host

theorem not_full : ¬SysSpec ascii full := no _ false ["10.1"] "10.1.2.3" (by decide +kernel)
theorem not_clamp : ¬SysSpec ascii clamp := no _ false ["10.0.0.1/33"] "10.0.0.1" (by decide +kernel)
theorem not_both : ¬SysSpec ascii both := fun hF => absurd (congrArg Except.toOption
  (sys_unique (by decide) (by decide) hF (sett false ["10.0.0.2"]) (fun _ _ => .ok true) (cs "10.0.0.1"))) (by decide +kernel)
theorem not_noport : ¬SysSpec ascii noport := no _ false ["a.b"] "a.b:80" (by decide +kernel)
theorem not_port : ¬SysSpec ascii port := no _ false ["10.0"] "10.0.0.1:80" (by decide +kernel)
theorem not_simpleAlways : ¬SysSpec ascii simpleAlways := no _ false [] "a" (by decide +kernel)
theorem not_stop : ¬SysSpec ascii stop := no _ false ["", "a.b"] "a.b" (by decide +kernel)
theorem not_first : ¬SysSpec ascii first := no _ false ["x", "a.b"] "a.b" (by decide +kernel)
end Wrong
end PyLean.CoreLibs.ValMod.Uq.Mac
