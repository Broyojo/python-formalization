import PyLean.CoreLibs.ValMod.JarLoad2
import PyLean.CoreLibs.ValMod.JarTupleWrong

/-! # `CookieJar.make_cookies` on the actual headers of a response (`Lib/http/cookiejar.py:1603-1668`) -/

namespace PyLean.CoreLibs.ValMod.Jm

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Jt
open PyLean.CoreLibs.ValMod.Uq (dget)
open PyLean.CoreLibs.ValMod.Jl.Lwp (words valOf)
open Wo (Reads bunch)

/-- `http2time(t)` by its body, in the year `cy` -/
abbrev httpT (cy : Int) (t : T) : Except V V := (http2time (Wpt cy) (.str t) ()).1
abbrev Ck := Jt.Ck
abbrev Clear := T × T × T
/-- A set of pairs: the name and the value of the cookie, and its attributes -/
abbrev Pairs := (T × Val) × List (T × Val)
/-- The policy and what is asked outside: `rfc2965`, `netscape`, `rfc2109_as_netscape` (none for None or no such attribute); `int(text)`, `int(time.time())` and the present year; the request -/
structure Env where
  rfc2965 : Bool
  netscape : Bool
  as2109 : Option Bool
  toInt : T → Option Int
  now : Int
  year : Int
  rq : Rq
def Env.w (E : Env) : Wt := ⟨lower, E.toInt, E.now⟩
/-- A cookie of the result, with its attribute `rfc2109` -/
structure Mk where
  c : Ck
  rfc2109 : Bool := false
deriving DecidableEq
/-- The calls in their order: `self.clear(domain, path, name)`, `_warn_unhandled_exception()` -/
inductive Ev | clear (a : Clear) | warn
deriving DecidableEq

/-! ## The body -/

/-- A cookie whose expiry is a text, as `Set-Cookie2: a=1; expires=...` gives it, is a TypeError at `:1571`, if its version is good. -/
def okVersion (w : Wt) (std : List (T × Val)) : Bool := match dget std (cs "version") with
  | some (.text t) => match w.toInt t with | some n => decide (0 ≤ n) | none => false
  | some (.num n) => decide (0 ≤ n)
  | _ => true
def dated (w : Wt) (t : Tup) : Bool := okVersion w t.2.2.1 && match dget t.2.2.1 (cs "expires") with | some (.text _) => true | _ => false
/-- `_cookies_from_attrs_set` (`:1594-1601`): the calls of `clear`, and the cookies or an exception -/
def each (w : Wt) (q : Rq) : List Tup → List Clear × Option (List Ck)
  | [] => ([], some [])
  | t :: r => if dated w t then ([], none) else let a := cookieFrom w q t; let x := each w q r; (a.2.toList ++ x.1, x.2.map (a.1.toList ++ ·))
def fromSets (w : Wt) (q : Rq) (l : List Pairs) : List Clear × Option (List Ck) := match normTuples w l with | .error _ => ([], none) | .ok ts => each w q ts
def setOf (l : List (T × Val)) : Option Pairs := match l with | p :: ps => some (p, ps) | [] => none
/-- `split_header_words(headers)` -/
def words2 (hs : List T) : List Pairs := (hs.flatMap words).filterMap fun l => setOf (l.map fun p => (p.1, valOf p.2))
def valV : V → Val | .str t => .text t | .int n => .num n | .flt n => .num n | _ => .missing
def pairV : V → T × Val | .tup [.str a, v] => (a, valV v) | _ => ([], .missing)
/-- `parse_ns_headers(headers)` by its body; none for its exception, that of `http2time` for a month that is none -/
def nsPairs (cy : Int) (hs : List T) : Option (List Pairs) := match Ja.nsF cy (hs.length + (hs.map List.length).sum + 2) (.lst (hs.map .str)) with
  | .ok (.lst l) => some (l.filterMap fun x => match x with | .lst l => setOf (l.map pairV) | _ => none)
  | _ => none
/-- `Cookie()` puts the domain in lower case. -/
def key (c : Ck) : T × T × T := (lower c.domain, c.path, c.name)
/-- `_process_rfc2109_cookies` (`:1603-1613`) for one cookie -/
def process (E : Env) (c : Ck) : Mk :=
  let asNs := match E.as2109 with | some b => b | none => !E.rfc2965
  if c.version = some 1 then ⟨if asNs then { c with version := some 0 } else c, true⟩ else ⟨c, false⟩
abbrev MakeF := Env → List T → List T → List Ev × List Mk
/-- **`make_cookies(response, request)`** (`:1615-1668`): `h2` are the headers Set-Cookie2 and `h1` the headers Set-Cookie of the response. -/
def make : MakeF := fun E h2 h1 =>
  if (h2 = [] ∧ h1 = []) ∨ (h1 = [] ∧ E.rfc2965 = false) ∨ (h2 = [] ∧ E.netscape = false) ∨ (E.netscape = false ∧ E.rfc2965 = false) then ([], [])
  else
    let a := fromSets E.w E.rq (words2 h2)
    let ea := a.1.map .clear ++ if a.2 = none then [.warn] else []
    let cookies : List Mk := (a.2.getD []).map (⟨·, false⟩)
    if h1 ≠ [] ∧ E.netscape = true then
      let b := match nsPairs E.year h1 with | none => ([], none) | some l => fromSets E.w E.rq l
      let eb := b.1.map .clear ++ if b.2 = none then [.warn] else []
      let ns := (b.2.getD []).map (process E)
      let ns := if E.rfc2965 = true then let lookup := cookies.map fun c => key c.c; ns.filter fun c => !lookup.contains (key c.c) else ns
      (ea ++ eb, cookies ++ ns)
    else (ea, cookies)

/-! ## The specification -/

/-- A tuple whose cookie raises: its version is good, or it has none, and its expiry is a text. -/
def Dated (w : Wt) (t : Tup) : Prop := (∃ v, Version w t.2.2.1 v) ∧ ∃ x, dget t.2.2.1 (cs "expires") = some (.text x)
/-- The cookies of the tuples, one by one, with the calls of `clear` for those that are over; an exception ends it, and there are no cookies then, but the calls before it were made. -/
inductive Each (w : Wt) (q : Rq) : List Tup → List Clear → Option (List Ck) → Prop
  | nil : Each w q [] [] (some [])
  | stop {t r} (h : Dated w t) : Each w q (t :: r) [] none
  | cons {t r c k ks o} (h : ¬Dated w t) (h1 : Cookie w q t (c, k)) (h2 : Each w q r ks o) : Each w q (t :: r) (k.toList ++ ks) (o.map (c.toList ++ ·))
/-- **What one kind of headers gives**: `One` says for each set of pairs whether it is dropped or its dicts, `Each` the cookies; a max-age without a value before every fault of its set is an exception before any call. -/
def Made (w : Wt) (q : Rq) (l : List Pairs) (ks : List Clear) (o : Option (List Ck)) : Prop :=
  ((∃ c ∈ l, Raises w c.2) ∧ ks = [] ∧ o = none) ∨ ((¬∃ c ∈ l, Raises w c.2) ∧ ∃ rs, All2 (One w) l rs ∧ Each w q (rs.filterMap id) ks o)
/-- The pairs of the headers Set-Cookie2, by the grammar of header words -/
def Words2 (hs : List T) (l : List Pairs) : Prop := ∃ iss : List (List Wo.Item), All2 Reads hs iss ∧ l = (iss.flatMap (bunch · [])).filterMap fun l => setOf (l.map fun p => (p.1, valOf p.2))
/-- The pairs of the headers Set-Cookie, cut at the semicolons (`Wo.pairsOf`, `Wo.param_is`), with the times of `http2time` -/
def NsWords (cy : Int) (hs : List T) (o : Option (List Pairs)) : Prop :=
  o = match (hs.map (fields 59)).mapM (Wo.pairsOf (httpT cy)) with | .error _ => none | .ok ls => some (ls.filterMap fun l => setOf (l.map fun p => (p.1, valV p.2)))
def Shown (ks : List Clear) (o : Option (List Ck)) (e : List Ev) : Prop := e = ks.map .clear ++ match o with | none => [.warn] | some _ => []
/-- A cookie of a Set-Cookie header with version 1 is one of RFC 2109; it becomes a Netscape cookie, version 0, if the policy says so, or says nothing and does not take RFC 2965. -/
def Ns (E : Env) (c : Ck) (m : Mk) : Prop :=
  (c.version ≠ some 1 ∧ m = ⟨c, false⟩) ∨ (c.version = some 1 ∧ m = ⟨{ c with version := if E.as2109 = some true ∨ E.as2109 = none ∧ E.rfc2965 = false then some 0 else some 1 }, true⟩)
/-- **`make_cookies`.** Without a header of a kind that the policy takes, nothing. Else the cookies of all Set-Cookie2 headers, and after them, if the policy takes Netscape cookies, those of the Set-Cookie headers; if it takes RFC 2965 too, one of these with the domain, path and name of a cookie of a Set-Cookie2 header is left out. An exception in the headers of one kind takes away all cookies of this kind, with a warning, and none of the other. -/
def MakeIs (f : MakeF) : Prop := ∀ E h2 h1, 0 ≤ E.year ∧ E.year ≤ 9000 →
  ((h1 = [] ∨ E.netscape = false) ∧ (h2 = [] ∨ E.rfc2965 = false) → f E h2 h1 = ([], [])) ∧
  (¬((h1 = [] ∨ E.netscape = false) ∧ (h2 = [] ∨ E.rfc2965 = false)) → ∃ l2 k2 o2 e2, Words2 h2 l2 ∧ Made E.w E.rq l2 k2 o2 ∧ Shown k2 o2 e2 ∧
    ((h1 = [] ∨ E.netscape = false) → f E h2 h1 = (e2, (o2.getD []).map (⟨·, false⟩))) ∧
    (h1 ≠ [] ∧ E.netscape = true → ∃ p k1 o1 e1 ms, NsWords E.year h1 p ∧ (p = none → k1 = [] ∧ o1 = none) ∧ (∀ l1, p = some l1 → Made E.w E.rq l1 k1 o1) ∧ Shown k1 o1 e1 ∧
      All2 (Ns E) ((o1.getD []).filter fun c => E.rfc2965 = false ∨ ∀ d ∈ o2.getD [], key d ≠ key c) ms ∧
      f E h2 h1 = (e2 ++ e1, (o2.getD []).map (⟨·, false⟩) ++ ms)))

/-! ## The proof -/

theorem okVersion_iff {w : Wt} {std : List (T × Val)} (h : ∀ v, dget std (cs "version") = some v → (∃ t, v = .text t) ∨ ∃ n, v = .num n) : okVersion w std = true ↔ ∃ v, Version w std v := by
  unfold okVersion Version
  cases e : dget std (cs "version") with
  | none => simp
  | some v =>
    rcases h v e with ⟨t, rfl⟩ | ⟨n, rfl⟩
    · dsimp only
      cases e2 : w.toInt t with
      | none => simp [e2]
      | some n => simp only [decide_eq_true_eq]; exact ⟨fun h => ⟨some n, .inr ⟨n, rfl, h, .inr ⟨t, rfl, e2⟩⟩⟩, by
          rintro ⟨v, ⟨h, _⟩ | ⟨m, rfl, h1, h | ⟨u, h, h2⟩⟩⟩
          · cases h
          · cases h
          · cases h; rw [e2] at h2; cases h2; exact h1⟩
    · simp
/-- `Typed` but for the expiry -/
def Typed0 (std : List (T × Val)) : Prop :=
  (∀ k ∈ [cs "domain", cs "path"], ∀ v, dget std k = some v → ∃ t, v = .text t) ∧ (∀ v, dget std (cs "port") = some v → v = .missing ∨ ∃ t, v = .text t) ∧
  (∀ v, dget std (cs "version") = some v → (∃ t, v = .text t) ∨ ∃ n, v = .num n) ∧ ∀ v, dget std (cs "expires") = some v → (∃ n, v = .num n) ∨ ∃ t, v = .text t
/-- A value as the two parsers give it: None or a text, for expires also a number -/
def Plain (ps : List (T × Val)) : Prop := ∀ p ∈ ps, p.2 = .missing ∨ (∃ t, p.2 = .text t) ∨ ∃ n, p.2 = .num n ∧ (lower p.1 = cs "expires")
theorem typed0_of {w : Wt} (hw : w.lower = lower) {c : Pairs} {t : Tup} (hp : Plain c.2) (h : One w c (some t)) : Typed0 t.2.2.1 := by
  rcases h with ⟨_, h⟩ | ⟨nf, std, rest, h, R⟩
  · cases h
  · injection h with h; subst h
    dsimp only
    have nomiss : ∀ k ∈ [cs "domain", cs "version", cs "path"], firstOf w c.2 k ≠ some .missing := fun k hk h => by
      obtain ⟨a, p, b, h1, h2, h3, h4⟩ := firstOf_split h
      exact nf ⟨a, p, b, h1, .inl ⟨by rw [h2]; simpa using hk, h3, by rw [h2]; exact h4⟩⟩
    have txt : ∀ p ∈ c.2, ∀ k ∈ [cs "domain", cs "path", cs "port", cs "version"], norm w p.1 = k → p.2 = .missing ∨ ∃ t, p.2 = .text t := fun p h k hk e => by
      rcases hp p h with h | h | ⟨n, _, h2⟩
      · exact .inl h
      · exact .inr h
      · have : norm w p.1 = cs "expires" := by unfold norm; rw [hw, h2]; exact if_pos (by decide)
        rw [this] at e; subst e; exact absurd hk (by decide)
    refine ⟨fun k hk v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · rcases List.mem_cons.1 hk with rfl | hk
      · rw [R.domain] at hv
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hv
        obtain ⟨p, h1, h2, h3⟩ := firstOf_some hu
        rcases txt p h1 _ (by simp) h2 with h | ⟨t, h⟩
        · exact absurd (hu.trans (by rw [← h3, h])) (nomiss _ (by simp))
        · rw [← h3, h]; exact ⟨_, rfl⟩
      · rw [List.mem_singleton] at hk; subst hk
        rw [R.value _ (by simp)] at hv
        obtain ⟨p, h1, h2, h3⟩ := firstOf_some hv
        rcases txt p h1 _ (by simp) h2 with h | ⟨t, h⟩
        · exact absurd (hv.trans (by rw [← h3, h])) (nomiss _ (by simp))
        · exact ⟨t, by rw [← h3, h]⟩
    · rw [R.value _ (by simp)] at hv
      obtain ⟨p, h1, h2, h3⟩ := firstOf_some hv
      rw [← h3]; exact txt p h1 _ (by simp) h2
    · rw [R.value _ (by simp)] at hv
      obtain ⟨p, h1, h2, h3⟩ := firstOf_some hv
      rcases txt p h1 _ (by simp) h2 with h | h
      · exact absurd (hv.trans (by rw [← h3, h])) (nomiss _ (by simp))
      · rw [← h3]; exact .inl h
    · rw [R.expires] at hv
      cases e : lastOf w c.2 (cs "max-age") with
      | some x => rw [e] at hv; injection hv with hv; exact .inl ⟨_, hv.symm⟩
      | none =>
        rw [e] at hv
        obtain ⟨p, h1, h2, h3⟩ := firstOf_some hv
        obtain ⟨h4, h5⟩ := List.mem_filter.1 h1
        rcases hp p h4 with h | h | ⟨n, h, _⟩
        · simp [h] at h5
        · rw [← h3]; exact .inr h
        · rw [← h3]; exact .inl ⟨n, h⟩
theorem bad_version {w : Wt} {q : Rq} {t : Tup} (h : okVersion w t.2.2.1 = false) : cookieFrom w q t = (none, none) := by
  obtain ⟨name, value, std, rest⟩ := t
  dsimp only at h
  unfold okVersion at h
  unfold cookieFrom
  dsimp only
  cases e : dget std (cs "version") with
  | none => rw [e] at h; cases h
  | some v =>
    rw [e] at h
    cases v with
    | text t =>
      dsimp only at h ⊢
      cases e2 : w.toInt t with
      | none => rfl
      | some n => rw [e2] at h; have : n < 0 := by simpa using h
                  simp only [this, if_true]
    | num n => have : n < 0 := by simpa using h
               simp only [this, if_true]
    | _ => cases h
theorem dated_iff {w : Wt} {t : Tup} (h : Typed0 t.2.2.1) : dated w t = true ↔ Dated w t := by
  unfold dated Dated
  rw [Bool.and_eq_true, okVersion_iff h.2.2.1]
  refine and_congr Iff.rfl ?_
  cases e : dget t.2.2.1 (cs "expires") with
  | none => simp
  | some v => cases v <;> simp
theorem each_is (w : Wt) (q : Rq) : ∀ ts : List Tup, (∀ t ∈ ts, Typed0 t.2.2.1) → Each w q ts (each w q ts).1 (each w q ts).2
  | [], _ => .nil
  | t :: r, h => by
    have ht := h t (by simp)
    unfold each
    by_cases hd : dated w t = true
    · rw [if_pos hd]; exact .stop ((dated_iff ht).1 hd)
    · rw [if_neg hd]
      refine .cons (c := (cookieFrom w q t).1) (k := (cookieFrom w q t).2) (fun h => hd ((dated_iff ht).2 h)) ?_ (each_is w q r fun t h' => h t (by simp [h']))
      by_cases hv : okVersion w t.2.2.1 = true
      · refine cookie_spec w q t ⟨ht.1, ht.2.1, ht.2.2.1, fun v hv' => ?_⟩
        rcases ht.2.2.2 v hv' with h | ⟨x, rfl⟩
        · exact h
        · exact absurd (by unfold dated; rw [hv, hv']; rfl) hd
      · rw [bad_version (by simpa using hv)]
        exact .inl ⟨fun h => hv ((okVersion_iff ht.2.2.1).2 h), rfl⟩
theorem fromSets_is {w : Wt} (hw : w.lower = lower) (q : Rq) (l : List Pairs) (hl : ∀ c ∈ l, Plain c.2) : Made w q l (fromSets w q l).1 (fromSets w q l).2 := by
  obtain ⟨h1, h2⟩ := norm_spec w l fun c hc p hp e => by
    rcases hl c hc p hp with h | h | ⟨n, _, h3⟩
    · exact .inl h
    · exact .inr h
    · have : norm w p.1 = cs "expires" := by unfold norm; rw [hw, h3]; exact if_pos (by decide)
      rw [this] at e; exact absurd e (by decide)
  unfold fromSets Made
  by_cases h : ∃ c ∈ l, Raises w c.2
  · rw [h1 h]; exact .inl ⟨h, rfl, rfl⟩
  · obtain ⟨rs, h3, h4⟩ := h2 h
    rw [h4]
    refine .inr ⟨h, rs, h3, each_is w q _ fun t ht => ?_⟩
    clear h1 h2 h4 h
    induction h3 with
    | nil => simp at ht
    | @cons c r l rs hc _ ih =>
      cases r with
      | none => exact ih (fun c h => hl c (by simp [h])) (by simpa using ht)
      | some u =>
        simp only [List.filterMap_cons, id, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact typed0_of hw (hl c (by simp)) hc
        · exact ih (fun c h => hl c (by simp [h])) ht
theorem set_mem {l : List (T × Val)} {c : Pairs} (h : setOf l = some c) : ∀ p ∈ c.2, p ∈ l := by
  cases l with
  | nil => cases h
  | cons a r => cases h; intro p hp; exact List.mem_cons_of_mem _ hp
theorem words2_is (hs : List T) : Words2 hs (words2 hs) ∧ ∀ c ∈ words2 hs, Plain c.2 := by
  constructor
  · have : ∃ iss : List (List Wo.Item), All2 Reads hs iss ∧ hs.flatMap words = iss.flatMap (bunch · []) := by
      induction hs with
      | nil => exact ⟨[], .nil, rfl⟩
      | cons t r ih =>
        obtain ⟨iss, h1, h2⟩ := ih
        obtain ⟨is, h⟩ := Wo.reads_ex _ t (Nat.lt_succ_self _)
        exact ⟨is :: iss, .cons h h1, by rw [List.flatMap_cons, List.flatMap_cons, h2, Jl.Lwp.words_is h]⟩
    obtain ⟨iss, h1, h2⟩ := this
    exact ⟨iss, h1, by unfold words2; rw [h2]⟩
  · intro c hc p hp
    obtain ⟨l, _, h⟩ := List.mem_filterMap.1 hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 (set_mem h p hp)
    cases hx : x.2 <;> simp [valOf]
theorem attr_value {h : T → Except V V} {p : T × Option T} {y : T × V} (ha : Wo.attrOf h p = .ok y) : y.2 = .none ∨ (∃ t, y.2 = .str t) ∨ (lower y.1 = cs "expires") := by
  unfold Wo.attrOf at ha
  dsimp only at ha
  generalize (if lower p.1 ∈ Wo.known then lower p.1 else p.1) = k at ha
  cases hv : p.2 with
  | none => rw [hv] at ha; cases ha; exact .inl rfl
  | some v =>
    rw [hv] at ha
    dsimp only at ha
    by_cases h1 : k = cs "version"
    · rw [if_pos h1] at ha; cases ha; exact .inr (.inl ⟨_, rfl⟩)
    · rw [if_neg h1] at ha
      by_cases h2 : k = cs "expires"
      · rw [if_pos h2] at ha
        cases hh : h (unq v) with
        | error e => rw [hh] at ha; cases ha
        | ok x => rw [hh] at ha; cases ha; right; right; dsimp only; rw [h2]; decide +kernel
      · rw [if_neg h2] at ha; cases ha; exact .inr (.inl ⟨_, rfl⟩)
/-- The values that `parse_ns_headers` gives -/
theorem ns_values {cy : Int} {l : List T} {ps : List (T × V)} (h : Wo.pairsOf (httpT cy) l = .ok ps) : ∀ c, setOf (ps.map fun p => (p.1, valV p.2)) = some c → Plain c.2 := by
  cases l with
  | nil => cases h; intro c hc; cases hc
  | cons t r =>
    unfold Wo.pairsOf at h
    dsimp only at h
    by_cases h0 : (Wo.param t).1 = []
    · rw [if_pos h0] at h; cases h; intro c hc; cases hc
    · rw [if_neg h0] at h
      cases hm : ((r.map Wo.param).filter (·.1 ≠ [])).mapM (Wo.attrOf (httpT cy)) with
      | error e => rw [hm] at h; cases h
      | ok al =>
        rw [hm] at h
        have h' := Except.ok.inj h
        subst h'
        intro c hc
        cases hc
        have hal : ∀ p ∈ al, p.2 = .none ∨ (∃ t, p.2 = .str t) ∨ (lower p.1 = cs "expires") := by
          clear h0
          generalize (r.map Wo.param).filter (·.1 ≠ []) = m at hm
          induction m generalizing al with
          | nil => cases hm; simp
          | cons a m ih =>
            rw [List.mapM_cons] at hm
            cases ha : Wo.attrOf (httpT cy) a with
            | error e => rw [ha] at hm; cases hm
            | ok y =>
              rw [ha] at hm
              cases hb : m.mapM (Wo.attrOf (httpT cy)) with
              | error e => rw [hb] at hm; cases hm
              | ok z =>
                rw [hb] at hm
                have := Except.ok.inj hm
                subst this
                intro p hp
                rcases List.mem_cons.1 hp with rfl | hp
                · exact attr_value ha
                · exact ih z rfl hb p hp
        intro p hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
        rcases List.mem_append.1 hx with hx | hx
        · rcases hal x hx with h | ⟨t, h⟩ | h
          · rw [h]; exact .inl rfl
          · rw [h]; exact .inr (.inl ⟨t, rfl⟩)
          · dsimp only; cases x.2 <;> simp [valV, h]
        · split at hx
          · simp at hx
          · simp at hx; subst hx; exact .inr (.inl ⟨_, rfl⟩)
theorem mapM_mem {A B : Type} {f : A → Except V B} : ∀ {l : List A} {r : List B}, l.mapM f = .ok r → ∀ y ∈ r, ∃ x ∈ l, f x = .ok y
  | [], r, h => by cases h; simp
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => rw [ha] at h; cases h
    | ok y =>
      rw [ha] at h
      cases hb : l.mapM f with
      | error e => rw [hb] at h; cases h
      | ok z =>
        rw [hb] at h
        have := Except.ok.inj h
        subst this
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨a, by simp, ha⟩
        · obtain ⟨u, h1, h2⟩ := mapM_mem hb x hx; exact ⟨u, by simp [h1], h2⟩
theorem nsPairs_is {cy : Int} (hc : 0 ≤ cy ∧ cy ≤ 9000) (hs : List T) : NsWords cy hs (nsPairs cy hs) ∧ ∀ l, nsPairs cy hs = some l → ∀ c ∈ l, Plain c.2 := by
  have hlen : ∀ (l : List T), ∀ t ∈ l, t.length ≤ (l.map List.length).sum := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => intro t ht; rcases List.mem_cons.1 ht with rfl | ht
                     · simp
                     · have := ih t ht; simp; omega
  have h := (Ja.wordValues_proven.2.2.2.2 cy hc).1 hs (hs.length + (hs.map List.length).sum + 2) (by omega) fun t ht => by have := hlen hs t ht; omega
  have key : NsWords cy hs (nsPairs cy hs) := by
    unfold NsWords nsPairs
    rw [h]
    show (match Wo.allOf (httpT cy) _ with | .ok (.lst l) => _ | _ => _) = _
    unfold Wo.allOf
    cases hm : (hs.map (fields 59)).mapM (Wo.pairsOf (httpT cy)) with
    | error e => rfl
    | ok ls =>
      show some _ = some _
      congr 1
      rw [List.filterMap_map]
      have e2 : ∀ l : List (T × V), setOf ((l.map Wo.kvV).map pairV) = setOf (l.map fun p => (p.1, valV p.2)) := fun l => by rw [List.map_map]; rfl
      induction ls with
      | nil => rfl
      | cons a ls _ =>
        clear hm h
        generalize a :: ls = m
        induction m with
        | nil => rfl
        | cons b m ih =>
          cases b with
          | nil => simpa [setOf] using ih
          | cons p b =>
            rw [List.filter_cons, if_pos (by simp), List.filterMap_cons, List.filterMap_cons]
            have := e2 (p :: b)
            simp only [Function.comp_def] at ih ⊢
            rw [this, ih]
  refine ⟨key, fun l hl c hc => ?_⟩
  unfold NsWords at key
  rw [hl] at key
  cases hm : (hs.map (fields 59)).mapM (Wo.pairsOf (httpT cy)) with
  | error e => rw [hm] at key; cases key
  | ok ls =>
    rw [hm] at key
    cases key
    obtain ⟨x, hx, h1⟩ := List.mem_filterMap.1 hc
    obtain ⟨y, _, h2⟩ := mapM_mem hm x hx
    exact ns_values h2 c h1
theorem process_ns (E : Env) (c : Ck) : Ns E c (process E c) := by
  unfold Ns process
  by_cases h : c.version = some 1
  · right; refine ⟨h, ?_⟩
    rw [if_pos h]
    rcases c with ⟨v⟩
    dsimp only at h; subst h
    rcases E with ⟨r, _, a⟩
    cases a with
    | none => cases r <;> rfl
    | some b => cases b <;> cases r <;> rfl
  · left; exact ⟨h, by rw [if_neg h]⟩
theorem process_key (E : Env) (c : Ck) : key (process E c).c = key c := by
  unfold process; dsimp only; split
  · cases E.as2109 with
    | none => cases E.rfc2965 <;> rfl
    | some b => cases b <;> rfl
  · rfl
theorem all2_map {A B : Type} {R : A → B → Prop} (f : A → B) (h : ∀ a, R a (f a)) : ∀ l, All2 R l (l.map f)
  | [] => .nil
  | a :: l => .cons (h a) (all2_map f h l)
theorem shown_is (ks : List Clear) (o : Option (List Ck)) : Shown ks o (ks.map .clear ++ if o = none then [.warn] else []) := by unfold Shown; cases o <;> rfl
theorem make_is : MakeIs make := by
  intro E h2 h1 hy
  have hquick : ((h2 = [] ∧ h1 = []) ∨ (h1 = [] ∧ E.rfc2965 = false) ∨ (h2 = [] ∧ E.netscape = false) ∨ (E.netscape = false ∧ E.rfc2965 = false)) ↔ ((h1 = [] ∨ E.netscape = false) ∧ (h2 = [] ∨ E.rfc2965 = false)) := by
    by_cases a : h1 = [] <;> by_cases b : h2 = [] <;> cases E.netscape <;> cases E.rfc2965 <;> simp [a, b]
  unfold make
  constructor
  · intro h; rw [if_pos (hquick.2 h)]
  · intro h; rw [if_neg (fun q => h (hquick.1 q))]
    obtain ⟨w1, w2⟩ := words2_is h2
    refine ⟨_, _, _, _, w1, fromSets_is rfl E.rq _ w2, shown_is _ _, fun hn => ?_, fun hn => ?_⟩
    · rw [if_neg (fun q => hn.elim q.1 fun e => by rw [q.2] at e; cases e)]
    · rw [if_pos hn]
      obtain ⟨n1, n2⟩ := nsPairs_is hy h1
      refine ⟨_, (match nsPairs E.year h1 with | none => ([], none) | some l => fromSets E.w E.rq l).1, (match nsPairs E.year h1 with | none => ([], none) | some l => fromSets E.w E.rq l).2, _, _, n1, fun h => ?_, fun l h => ?_, shown_is _ _, all2_map (process E) (process_ns E) _, ?_⟩
      · rw [h]; exact ⟨rfl, rfl⟩
      · rw [h]; exact fromSets_is rfl E.rq l (n2 l h)
      · dsimp only
        congr 2
        generalize (match nsPairs E.year h1 with | none => ([], none) | some l => fromSets E.w E.rq l : List Clear × Option (List Ck)).2.getD [] = B
        generalize (fromSets E.w E.rq (words2 h2)).2.getD [] = A
        cases hr : E.rfc2965 with
        | false => simp only [Bool.false_eq_true, if_false, true_or, decide_true]; rw [List.filter_eq_self.2 (fun _ _ => rfl)]
        | true =>
          simp only [if_true]
          rw [List.filter_map]; congr 1
          refine List.filter_congr fun c _ => ?_
          simp only [Function.comp_def, process_key, List.map_map, Bool.true_eq_false, false_or]
          rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, List.mem_map, decide_eq_true_eq]
          exact ⟨fun h d hd e => h ⟨d, hd, e⟩, fun h ⟨d, hd, e⟩ => h d hd e⟩
end PyLean.CoreLibs.ValMod.Jm

namespace PyLean.CoreLibs.ValMod.Jm

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Jt
open PyLean.CoreLibs.ValMod.Uq (dget)

/-! ## The specification leaves nothing open but the order of the other attributes -/

def bare (c : Ck) : Ck := { c with rest := [] }
def bareM (m : Mk) : Mk := { m with c := bare m.c }
theorem last_split {c : Nat} {a b a' b' : T} (h : a ++ c :: b = a' ++ c :: b') (h1 : c ∉ b) (h2 : c ∉ b') : a = a' := by
  rcases List.append_eq_append_iff.1 h with ⟨m, e1, e2⟩ | ⟨m, e1, e2⟩
  · cases m with
    | nil => simpa using e1.symm
    | cons x m => injection e2 with _ e2; exact absurd (by rw [e2]; simp) h1
  · cases m with
    | nil => simpa using e1
    | cons x m => injection e2 with _ e2; exact absurd (by rw [e2]; simp) h2
theorem version_det {w : Wt} {s : List (T × Val)} {v v' : Option Int} (h : Version w s v) (h' : Version w s v') : v = v' := by
  rcases h with ⟨h, rfl⟩ | ⟨n, rfl, _, h | ⟨t, h, h2⟩⟩ <;> rcases h' with ⟨h', rfl⟩ | ⟨n', rfl, _, h' | ⟨t', h', h2'⟩⟩ <;> rw [h] at h' <;> cases h' <;> first | rfl | rw [← h2, ← h2']
theorem path_det {q : Rq} {s : List (T × Val)} {v : Option Int} {p p' : T} {g g' : Bool} (h : Path q s v p g) (h' : Path q s v p' g') : p = p' ∧ g = g' := by
  rcases h with ⟨rfl, t, h1, h2, rfl⟩ | ⟨rfl, h1, h2⟩ <;> rcases h' with ⟨rfl, t', h1', h2', rfl⟩ | ⟨rfl, h1', h2'⟩
  · rw [h2] at h2'; cases h2'; exact ⟨rfl, rfl⟩
  · rcases h1' with h | h <;> rw [h2] at h <;> cases h; exact absurd rfl h1
  · rcases h1 with h | h <;> rw [h2'] at h <;> cases h; exact absurd rfl h1'
  · refine ⟨?_, rfl⟩
    rcases h2 with ⟨h, rfl⟩ | ⟨a, b, h, h3, rfl⟩ <;> rcases h2' with ⟨h', rfl⟩ | ⟨a', b', h', h3', rfl⟩
    · rfl
    · exact absurd (by rw [h']; simp) h
    · exact absurd (by rw [h]; simp) h'
    · rw [last_split (h.symm.trans h') h3 h3']
theorem domain_det {q : Rq} {s : List (T × Val)} {d d' : T} {g g' o o' : Bool} (h : Domain q s d g o) (h' : Domain q s d' g' o') : d = d' ∧ g = g' ∧ o = o' := by
  rcases h with ⟨rfl, rfl, h, rfl⟩ | ⟨rfl, t, rfl, ⟨rfl, h⟩ | ⟨rfl, h, hn⟩⟩ <;> rcases h' with ⟨rfl, rfl, h', rfl⟩ | ⟨rfl, t', rfl, ⟨rfl, h'⟩ | ⟨rfl, h', hn'⟩⟩ <;> rw [h] at h' <;> cases h'
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact absurd rfl (hn' t)
  · exact absurd rfl (hn t')
  · exact ⟨rfl, rfl, rfl⟩
theorem filter_det {p : Nat → Bool} {t u : T} (h : u.Sublist t) (h1 : ∀ c ∈ u, p c = false) (h2 : ∀ c, p c = false → u.count c = t.count c) : u = t.filter fun c => !p c := by
  have a : u.Sublist (t.filter fun c => !p c) := by
    have := h.filter fun c => !p c
    rwa [List.filter_eq_self.2 (fun c hc => by simp [h1 c hc])] at this
  refine a.eq_of_length_le ?_
  have hp : (t.filter fun c => !p c).Perm u := List.perm_iff_count.2 fun c => by
    cases hc : p c with
    | false => rw [List.count_filter (by simp [hc]), h2 c hc]
    | true => rw [List.count_eq_zero.2 (fun h => by simp [hc] at h), List.count_eq_zero.2 (fun h => by rw [h1 c h] at hc; cases hc)]
  exact Nat.le_of_eq hp.length_eq
theorem port_det {q : Rq} {s : List (T × Val)} {p p' : Val} {g g' : Bool} (h : Port q s p g) (h' : Port q s p' g') : p = p' ∧ g = g' := by
  rcases h with ⟨rfl, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ | ⟨rfl, t, u, h, rfl, h1, h2, h3⟩ <;> rcases h' with ⟨rfl, ⟨h', rfl⟩ | ⟨h', rfl⟩⟩ | ⟨rfl, t', u', h', rfl, h1', h2', h3'⟩ <;> rw [h] at h' <;> cases h'
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rw [filter_det h1 h2 h3, filter_det h1' h2' h3']; exact ⟨rfl, rfl⟩
/-- Two tuples with one name, one value and the same answers of their first dicts -/
def Same (t t' : Tup) : Prop := t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧ ∀ k, dget t.2.2.1 k = dget t'.2.2.1 k
theorem cookie_det {w : Wt} {q : Rq} {t t' : Tup} (ht : Same t t') {c c' : Option Ck} {k k' : Option Clear} (h : Cookie w q t (c, k)) (h' : Cookie w q t' (c', k')) : k = k' ∧ c.map bare = c'.map bare := by
  obtain ⟨n, x, s, r⟩ := t; obtain ⟨n', x', s', r'⟩ := t'
  obtain ⟨rfl, rfl, e⟩ := ht
  dsimp only at e
  have ver : ∀ v, Version w s' v ↔ Version w s v := fun v => by unfold Version; rw [e]
  have pa : ∀ v p g, Path q s' v p g ↔ Path q s v p g := fun v p g => by unfold Path; rw [e]
  have dom : ∀ d g o, Domain q s' d g o ↔ Domain q s d g o := fun d g o => by unfold Domain; rw [e]
  have po : ∀ p g, Port q s' p g ↔ Port q s p g := fun p g => by unfold Port; rw [e]
  unfold Cookie at h h'
  dsimp only at h h'
  simp only [ver, pa, dom, po, ← e] at h'
  rcases h with ⟨h, h1⟩ | ⟨v, p, pg, d, dg, o, pt, sg, a1, a2, a3, a4, a5⟩ <;> rcases h' with ⟨h', h1'⟩ | ⟨v', p', pg', d', dg', o', pt', sg', b1, b2, b3, b4, b5⟩
  · cases h1; cases h1'; exact ⟨rfl, rfl⟩
  · exact absurd ⟨_, b1⟩ h
  · exact absurd ⟨_, a1⟩ h'
  · obtain rfl := version_det a1 b1
    obtain ⟨rfl, rfl⟩ := path_det a2 b2
    obtain ⟨rfl, rfl, rfl⟩ := domain_det a3 b3
    obtain ⟨rfl, rfl⟩ := port_det a4 b4
    rcases a5 with ⟨m, m1, m2, m3⟩ | ⟨c1, m0, m1, m2, m3, _, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩ <;> rcases b5 with ⟨m', n1, n2, n3⟩ | ⟨c2, n0, n1, n2, n3, _, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩
    · cases m3; cases n3; exact ⟨rfl, rfl⟩
    · exfalso; rcases n15 with ⟨h, _⟩ | ⟨j, h, h2, _⟩ <;> rw [m1] at h <;> cases h; omega
    · exfalso; rcases m15 with ⟨h, _⟩ | ⟨j, h, h2, _⟩ <;> rw [n1] at h <;> cases h; omega
    · cases m0; cases n0
      refine ⟨rfl, ?_⟩
      have ex : c1.expires = c2.expires ∧ c1.discard = c2.discard := by
        rcases m15 with ⟨h, a, b⟩ | ⟨j, h, _, a, b⟩ <;> rcases n15 with ⟨h', a', b'⟩ | ⟨j', h', _, a', b'⟩ <;> rw [h] at h' <;> cases h' <;> rw [a, b, a', b'] <;> exact ⟨rfl, rfl⟩
      obtain ⟨e1, e2⟩ := ex
      cases c1; cases c2
      simp only at m1 m2 m3 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 n1 n2 n3 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 e1 e2
      subst m1 m2 m3 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 n1 e1 e2
      subst n2 n3 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14
      rfl
theorem one_det {w : Wt} {c : Pairs} {r r' : Option Tup} (h : One w c r) (h' : One w c r') : (r = none ∧ r' = none) ∨ ∃ t t', r = some t ∧ r' = some t' ∧ Same t t' := by
  rcases h with ⟨h, rfl⟩ | ⟨h, s, x, rfl, R⟩ <;> rcases h' with ⟨h', rfl⟩ | ⟨h', s', x', rfl, R'⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact absurd h h'
  · exact absurd h' h
  · refine .inr ⟨_, _, rfl, rfl, rfl, rfl, fun k => ?_⟩
    dsimp only
    by_cases hk : known k = true
    · rcases (known_iff k).1 hk with h | h | rfl | rfl | h
      · rw [R.bool k h, R'.bool k h]
      · rw [R.value k h, R'.value k h]
      · rw [R.domain, R'.domain]
      · rw [R.expires, R'.expires]
      · rw [R.other k (.inr h), R'.other k (.inr h)]
    · rw [R.other k (.inl (by simpa using hk)), R'.other k (.inl (by simpa using hk))]
theorem each_det {w : Wt} {q : Rq} {ts ts' : List Tup} (ht : All2 Same ts ts') {k k' : List Clear} {o o' : Option (List Ck)} (h : Each w q ts k o) (h' : Each w q ts' k' o') : k = k' ∧ o.map (·.map bare) = o'.map (·.map bare) := by
  induction ht generalizing k k' o o' with
  | nil => cases h; cases h'; exact ⟨rfl, rfl⟩
  | @cons t t' r r' a _ ih =>
    have dd : Dated w t ↔ Dated w t' := by unfold Dated Version; simp only [a.2.2]
    cases h with
    | stop h => cases h' with
      | stop h' => exact ⟨rfl, rfl⟩
      | cons h' _ _ => exact absurd (dd.1 h) h'
    | cons h h1 h2 => cases h' with
      | stop h' => exact absurd (dd.2 h') h
      | @cons _ _ c' k2 ks' o2 h' h1' h2' =>
        obtain ⟨rfl, e1⟩ := cookie_det a h1 h1'
        obtain ⟨rfl, e2⟩ := ih h2 h2'
        refine ⟨rfl, ?_⟩
        rename_i c1 _ _ o1
        rw [Option.map_map, Option.map_map]
        have f1 : ∀ (c : Option Ck) (o : Option (List Ck)), o.map ((·.map bare) ∘ (c.toList ++ ·)) = (o.map (·.map bare)).map ((c.map bare).toList ++ ·) := by intro c o; cases o <;> cases c <;> simp
        rw [f1, f1, e1, e2]
theorem made_det {w : Wt} {q : Rq} {l : List Pairs} {k k' : List Clear} {o o' : Option (List Ck)} (h : Made w q l k o) (h' : Made w q l k' o') : k = k' ∧ o.map (·.map bare) = o'.map (·.map bare) := by
  rcases h with ⟨h, rfl, rfl⟩ | ⟨h, rs, a, b⟩ <;> rcases h' with ⟨h', rfl, rfl⟩ | ⟨h', rs', a', b'⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd h h'
  · exact absurd h' h
  · refine each_det ?_ b b'
    clear b b' h h'
    induction a generalizing rs' with
    | nil => cases a'; exact .nil
    | cons h _ ih => cases a' with
      | cons h' a' =>
        rcases one_det h h' with ⟨rfl, rfl⟩ | ⟨t, t', rfl, rfl, hs⟩
        · have := ih _ a'; exact this
        · have := ih _ a'; exact .cons hs this
theorem words2_det {hs : List T} {l : List Pairs} (h : Words2 hs l) : l = words2 hs := by
  obtain ⟨iss, h1, rfl⟩ := h
  unfold words2; congr 1
  induction h1 with
  | nil => rfl
  | cons h _ ih => rw [List.flatMap_cons, List.flatMap_cons, ← ih, Jl.Lwp.words_is h]
theorem ns_det {E : Env} : ∀ {l l' : List Ck} {m m' : List Mk}, l.map bare = l'.map bare → All2 (Ns E) l m → All2 (Ns E) l' m' → m.map bareM = m'.map bareM
  | [], [], _, _, _, .nil, .nil => rfl
  | [], _ :: _, _, _, h, _, _ => by cases h
  | _ :: _, [], _, _, h, _, _ => by cases h
  | c :: l, c' :: l', _, _, h, .cons (b := x) h1 h2, .cons (b := x') h1' h2' => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    refine ⟨?_, ns_det h.2 h2 h2'⟩
    have hv : c.version = c'.version := by have := congrArg Jt.Ck.version h.1; exact this
    rcases h1 with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases h1' with ⟨a', rfl⟩ | ⟨a', rfl⟩
    · unfold bareM; rw [show bare c = bare c' from h.1]
    · exact absurd (hv.trans a') a
    · exact absurd (hv.symm.trans a) a'
    · unfold bareM; dsimp only
      have := congrArg (fun z : Ck => { z with version := if E.as2109 = some true ∨ E.as2109 = none ∧ E.rfc2965 = false then some 0 else some 1 }) h.1
      exact congrArg (Mk.mk · true) this
/-- **`make_cookies` is fixed**: the calls, and the cookies but for the order of the attributes that are not of the standards. -/
def Fixed : Prop := ∀ f g, MakeIs f → MakeIs g → ∀ E h2 h1, 0 ≤ E.year ∧ E.year ≤ 9000 → (f E h2 h1).1 = (g E h2 h1).1 ∧ (f E h2 h1).2.map bareM = (g E h2 h1).2.map bareM
theorem fixed : Fixed := by
  intro f g hf hg E h2 h1 hy
  obtain ⟨a, b⟩ := hf E h2 h1 hy
  obtain ⟨a', b'⟩ := hg E h2 h1 hy
  by_cases h : (h1 = [] ∨ E.netscape = false) ∧ (h2 = [] ∨ E.rfc2965 = false)
  · rw [a h, a' h]; exact ⟨rfl, rfl⟩
  · obtain ⟨l, k, o, e, w1, m1, s1, x1, y1⟩ := b h
    obtain ⟨l', k', o', e', w1', m1', s1', x1', y1'⟩ := b' h
    rw [words2_det w1] at m1; rw [words2_det w1'] at m1'
    have sh : ∀ {k : List Clear} {o o' : Option (List Ck)} {e e' : List Ev}, o.map (·.map bare) = o'.map (·.map bare) → Shown k o e → Shown k o' e' → e = e' := by
      intro k o o' e e' h h1 h2; unfold Shown at h1 h2; rw [h1, h2]; cases o <;> cases o' <;> first | rfl | cases h
    have gd : ∀ {o o' : Option (List Ck)}, o.map (·.map bare) = o'.map (·.map bare) → (o.getD []).map bare = (o'.getD []).map bare := by
      intro o o' h; cases o <;> cases o' <;> first | rfl | exact Option.some.inj h | cases h
    have mb : ∀ {l l' : List Ck}, l.map bare = l'.map bare → (l.map fun c => (⟨c, false⟩ : Mk)).map bareM = (l'.map fun c => (⟨c, false⟩ : Mk)).map bareM := by
      intro l l' h; have := congrArg (List.map fun c => (⟨c, false⟩ : Mk)) h; simpa [List.map_map, Function.comp_def, bareM] using this
    obtain ⟨rfl, eo⟩ := made_det m1 m1'
    obtain rfl := sh eo s1 s1'
    by_cases hn : h1 = [] ∨ E.netscape = false
    · rw [x1 hn, x1' hn]; exact ⟨rfl, mb (gd eo)⟩
    · have hn : h1 ≠ [] ∧ E.netscape = true := by simpa using hn
      obtain ⟨p, k2, o2, e2, ms, n1, n2, n3, n4, n5, n6⟩ := y1 hn
      obtain ⟨p', k2', o2', e2', ms', n1', n2', n3', n4', n5', n6'⟩ := y1' hn
      have hp : p = p' := by unfold NsWords at n1 n1'; rw [n1, n1']
      subst hp
      have : k2 = k2' ∧ o2.map (·.map bare) = o2'.map (·.map bare) := by
        cases p with
        | none => obtain ⟨rfl, rfl⟩ := n2 rfl; obtain ⟨rfl, rfl⟩ := n2' rfl; exact ⟨rfl, rfl⟩
        | some l => exact made_det (n3 l rfl) (n3' l rfl)
      obtain ⟨rfl, eo2⟩ := this
      obtain rfl := sh eo2 n4 n4'
      rw [n6, n6']
      refine ⟨rfl, ?_⟩
      dsimp only
      rw [List.map_append, List.map_append, mb (gd eo)]
      congr 1
      refine ns_det ?_ n5 n5'
      have ff : ∀ (A B : List Ck), (B.filter fun c => decide (E.rfc2965 = false ∨ ∀ d ∈ A, key d ≠ key c)).map bare = (B.map bare).filter fun c => decide (E.rfc2965 = false ∨ ∀ d ∈ A.map bare, key d ≠ key c) := by
        intro A B; rw [List.filter_map]; congr 1
        refine List.filter_congr fun c _ => ?_
        simp only [Function.comp_def, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; rfl
      rw [ff, ff, gd eo, gd eo2]

/-- The entry -/
def MakeValues : Prop := MakeIs make ∧ Fixed
theorem makeValues_proven : MakeValues := ⟨make_is, fixed⟩

/-! ## Wrong functions -/

def dig (t : T) : Option Int := match t with | [c] => if 48 ≤ c ∧ c ≤ 57 then some ((c : Int) - 48) else none | _ => none
def env (r n : Bool) (a : Option Bool) : Env := ⟨r, n, a, dig, 1000, 2026, ⟨cs "/x/y", cs "h.local", .text (cs "80"), id, fun c => c == 32⟩⟩
/-- No Netscape cookie is left out. -/
def wBoth : MakeF := fun E h2 h1 => let a := make E h2 []; let b := make E [] h1; if h2 ≠ [] ∧ h1 ≠ [] ∧ E.rfc2965 ∧ E.netscape then (a.1 ++ b.1, a.2 ++ b.2) else make E h2 h1
/-- One is left out also if the policy does not take RFC 2965. -/
def wAlways : MakeF := fun E h2 h1 => let r := make E h2 h1; (r.1, r.2.take 1 ++ (r.2.drop 1).filter fun m => !(r.2.take 1).any fun d => key d.c = key m.c)
/-- The Netscape cookie wins. -/
def wNs : MakeF := fun E h2 h1 => let a := make E h2 []; let b := make E [] h1; if h2 ≠ [] ∧ h1 ≠ [] ∧ E.rfc2965 ∧ E.netscape then (a.1 ++ b.1, (a.2.filter fun m => !b.2.any fun d => key d.c = key m.c) ++ b.2) else make E h2 h1
/-- The names alone are compared. -/
def wName : MakeF := fun E h2 h1 => let a := make E h2 []; let b := make E [] h1; if h2 ≠ [] ∧ h1 ≠ [] ∧ E.rfc2965 ∧ E.netscape then (a.1 ++ b.1, a.2 ++ b.2.filter fun m => !a.2.any fun d => d.c.name = m.c.name) else make E h2 h1
/-- The policy is not asked whether it takes Netscape cookies. -/
def wPolicy : MakeF := fun E h2 h1 => make { E with netscape := true } h2 h1
/-- A cookie of RFC 2109 keeps its version, whatever the policy says. -/
def wKeep : MakeF := fun E h2 h1 => make { E with as2109 := some false } h2 h1
/-- An exception takes away all cookies. -/
def wLost : MakeF := fun E h2 h1 => let r := make E h2 h1; if r.1.contains .warn then (r.1, []) else r
/-- An exception takes away only the cookies of its header. -/
def wEach : MakeF := fun E h2 h1 => if E.rfc2965 = false ∧ h2 = [] then ((h1.map fun h => make E [] [h]).flatMap (·.1), (h1.map fun h => make E [] [h]).flatMap (·.2)) else make E h2 h1
/-- No warning -/
def wQuiet : MakeF := fun E h2 h1 => let r := make E h2 h1; (r.1.filter (· ≠ .warn), r.2)
/-- An old cookie is not cleared. -/
def wClear : MakeF := fun E h2 h1 => let r := make E h2 h1; (r.1.filter (· = .warn), r.2)
theorem wrong_of {f : MakeF} (r n : Bool) (a : Option Bool) (h2 h1 : List String)
    (h : ¬((f (env r n a) (h2.map cs) (h1.map cs)).1 = (make (env r n a) (h2.map cs) (h1.map cs)).1 ∧ (f (env r n a) (h2.map cs) (h1.map cs)).2.map bareM = (make (env r n a) (h2.map cs) (h1.map cs)).2.map bareM)) : ¬MakeIs f :=
  fun hf => h (fixed f make hf make_is _ _ _ ⟨by show (0 : Int) ≤ 2026; decide, by show (2026 : Int) ≤ 9000; decide⟩)
def MakeWrong : Prop := ¬MakeIs wBoth ∧ ¬MakeIs wAlways ∧ ¬MakeIs wNs ∧ ¬MakeIs wName ∧ ¬MakeIs wPolicy ∧ ¬MakeIs wKeep ∧ ¬MakeIs wLost ∧ ¬MakeIs wEach ∧ ¬MakeIs wQuiet ∧ ¬MakeIs wClear
set_option maxRecDepth 8000 in
theorem makeWrong_proven : MakeWrong :=
  ⟨wrong_of true true none ["a=1; path=/"] ["a=2; path=/"] (by decide +kernel), wrong_of false true none ["a=1; path=/"] ["a=2; path=/"] (by decide +kernel), wrong_of true true none ["a=1; path=/"] ["a=2; path=/"] (by decide +kernel),
   wrong_of true true none ["a=1; path=/"] ["a=2; path=/z"] (by decide +kernel), wrong_of true false none ["a=1"] ["b=2"] (by decide +kernel), wrong_of false true none [] ["a=1; version=1"] (by decide +kernel),
   wrong_of true true none ["a=1"] ["b=2; max-age"] (by decide +kernel), wrong_of false true none [] ["a=1", "b=2; max-age"] (by decide +kernel), wrong_of false true none [] ["b=2; max-age"] (by decide +kernel), wrong_of false true none [] ["b=2; max-age=0"] (by decide +kernel)⟩

end PyLean.CoreLibs.ValMod.Jm
