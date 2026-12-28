import PyLean.CoreLibs.ValMod.UqOpen

/-! # More handlers of `Lib/urllib/request.py` on actual requests: `do_open` -/

namespace PyLean.CoreLibs.ValMod.Uq

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

/-! ## `do_open` (`:1295-1358`) -/

/-- What the connection sees -/
inductive Ev
  | connect (host : T) | debuglevel | tunnel (host : T) (headers : Hd)
  | request (method selector : T) (headers : Hd) (chunked : Bool) | getresponse | close | sockClose
deriving DecidableEq
/-- The end: the response, with the URL of the request; URLError of the exception `k`; or `k` itself -/
inductive End | response (url : T) | urlError (k : Nat) | raises (k : Nat) | noHost
deriving DecidableEq
structure Ro extends Rq where
  host : Option T
  method : T
  selector : T
  fullUrl : T
  tunnelHost : Option T
/-- What the connection does: `request` raises (an OSError or not), `getresponse` raises, `h.sock` is there. -/
structure Net where
  requestFails : Option (Bool × Nat) := none
  responseFails : Option Nat := none
  sock : Bool := false

def updateAll (d l : Hd) : Hd := l.foldl (fun d p => dset d p.1 p.2) d
def ddel (d : Hd) (k : T) : Hd := d.filter fun p => p.1 ≠ k

def doOpen (title : T → T) (N : Net) (r : Ro) : List Ev × End := Id.run do
  let host := r.host.getD []
  if host = [] then return ([], .noHost)
  let mut log := [.connect host, .debuglevel]
  let mut headers := updateAll [] r.unred
  headers := updateAll headers r.headers
  headers := dset headers (cs "Connection") (cs "close")
  headers := headers.foldl (fun d p => dset d (title p.1) p.2) []
  if r.tunnelHost.getD [] ≠ [] then
    let mut tunnelHeaders : Hd := []
    match dget headers (cs "Proxy-Authorization") with
    | some v =>
      tunnelHeaders := dset tunnelHeaders (cs "Proxy-Authorization") v
      headers := ddel headers (cs "Proxy-Authorization")
    | none => pure ()
    log := log ++ [.tunnel (r.tunnelHost.getD []) tunnelHeaders]
  log := log ++ [.request r.method r.selector headers (r.has (cs "Transfer-encoding"))]
  match N.requestFails with
  | some (true, k) => return (log ++ [.close], .urlError k)
  | some (false, k) => return (log ++ [.close], .raises k)
  | none =>
    match N.responseFails with
    | some k => return (log ++ [.getresponse, .close], .raises k)
    | none => return (log ++ [.getresponse] ++ (if N.sock then [.sockClose] else []), .response r.fullUrl)

/-- The value that the request has for the title `n`: `close` for Connection, else that of its header
with this title, a redirected one before the others. -/
def Sent (title : T → T) (r : Rq) (n v : T) : Prop :=
  (n = cs "Connection" ∧ v = cs "close") ∨ (n ≠ cs "Connection" ∧ ∃ m, title m = n ∧ r.get m = some v)
/-- `d` has for each name the values that `P` says, and a name once. -/
def Exactly (d : Hd) (P : T → T → Prop) : Prop := (d.map Prod.fst).Nodup ∧ ∀ n v, dget d n = some v ↔ P n v

theorem nodup_dset {A : Type} (d : List (T × A)) (k : T) (a : A) (h : (d.map Prod.fst).Nodup) : ((dset d k a).map Prod.fst).Nodup := by
  rw [keys_dset]; split
  · exact h
  · rename_i h2; exact List.nodup_append.2 ⟨h, by simp, by rintro x hx y hy rfl; simp at hy; subst hy; exact h2 hx⟩
theorem mem_dget {A : Type} : ∀ (d : List (T × A)), (d.map Prod.fst).Nodup → ∀ n v, dget d n = some v ↔ (n, v) ∈ d
  | [], _, n, v => by simp [dget]
  | p :: d, h, n, v => by
    obtain ⟨k, a⟩ := p
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases e : k = n
    · subst e
      simp only [dget, if_true, Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
      refine ⟨fun h => .inl h.symm, ?_⟩
      rintro (h2 | h2)
      · exact h2.symm
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) h2) h.1
    · simp only [dget, e, if_false, List.mem_cons, Prod.mk.injEq, Ne.symm e, false_and, false_or]
      exact mem_dget d h.2 n v
/-- The last value for a name in a list of pairs -/
theorem upd_get : ∀ (l d : Hd), (l.map Prod.fst).Nodup → ∀ n, dget (updateAll d l) n = (dget l n).or (dget d n)
  | [], d, _, n => by simp [updateAll, dget]
  | p :: l, d, h, n => by
    simp only [List.map_cons, List.nodup_cons] at h
    show dget (updateAll (dset d p.1 p.2) l) n = _
    rw [upd_get l _ h.2, dget_dset]
    by_cases e : p.1 = n
    · have : dget l n = none := by
        cases h1 : dget l n with
        | none => rfl
        | some v => exact absurd (List.mem_map_of_mem (f := Prod.fst) ((mem_dget l h.2 n v).1 h1)) (e ▸ h.1)
      simp [dget, e, this]
    · simp [dget, e]
theorem upd_nodup : ∀ (l d : Hd), (d.map Prod.fst).Nodup → ((updateAll d l).map Prod.fst).Nodup
  | [], _, h => h
  | p :: l, d, h => upd_nodup l _ (nodup_dset d p.1 p.2 h)
/-- New names, one for each old one -/
theorem ren_get (f : T → T) : ∀ (l d : Hd), (l.map fun p => f p.1).Nodup → ∀ n v,
    dget (l.foldl (fun d p => dset d (f p.1) p.2) d) n = some v ↔ (∃ m, f m = n ∧ (m, v) ∈ l) ∨ ((∀ p ∈ l, f p.1 ≠ n) ∧ dget d n = some v)
  | [], d, _, n, v => by simp
  | p :: l, d, h, n, v => by
    obtain ⟨k, a⟩ := p
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rw [List.foldl_cons, ren_get f l _ h.2]
    simp only [dget_dset, List.mem_cons, Prod.mk.injEq, forall_eq_or_imp]
    by_cases e : f k = n
    · subst e
      simp only [if_true, Option.some.injEq, ne_eq, not_true, false_and, or_false]
      constructor
      · rintro (⟨m, h1, h2⟩ | ⟨_, rfl⟩)
        · exact ⟨m, h1, .inr h2⟩
        · exact ⟨k, rfl, .inl ⟨rfl, rfl⟩⟩
      · rintro ⟨m, h1, ⟨rfl, rfl⟩ | h2⟩
        · exact .inr ⟨fun p hp => h.1 p hp, rfl⟩
        · exact .inl ⟨m, h1, h2⟩
    · simp only [e, if_false, ne_eq, not_false_iff, true_and]
      constructor
      · rintro (⟨m, h1, h2⟩ | h1)
        · exact .inl ⟨m, h1, .inr h2⟩
        · exact .inr h1
      · rintro (⟨m, h1, ⟨rfl, rfl⟩ | h2⟩ | h1)
        · exact absurd h1 e
        · exact .inl ⟨m, h1, h2⟩
        · exact .inr h1
theorem ren_nodup (f : T → T) : ∀ (l d : Hd), (d.map Prod.fst).Nodup → ((l.foldl (fun d p => dset d (f p.1) p.2) d).map Prod.fst).Nodup
  | [], _, h => h
  | p :: l, d, h => ren_nodup f l _ (nodup_dset d (f p.1) p.2 h)

/-- The headers with their titles, before a tunnel takes its own -/
def titled (title : T → T) (r : Rq) : Hd :=
  (dset (updateAll (updateAll [] r.unred) r.headers) (cs "Connection") (cs "close")).foldl (fun d p => dset d (title p.1) p.2) []
/-- The two dicts have a name once. -/
def Rq.Dicts (r : Rq) : Prop := (r.headers.map Prod.fst).Nodup ∧ (r.unred.map Prod.fst).Nodup

theorem nodup_map_on {A B : Type} (f : A → B) : ∀ (l : List A), l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, h, hf => by
    simp only [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on f l h.2 fun x hx y hy => hf x (by simp [hx]) y (by simp [hy])⟩
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
    exact h.1 (hf x (by simp [hx]) a (by simp) e ▸ hx)

theorem titled_is (title : T → T) (r : Rq) (hd : r.Dicts) (ht : title (cs "Connection") = cs "Connection")
    (hi : ∀ m m', r.get m ≠ none → (r.get m' ≠ none ∨ m' = cs "Connection") → title m = title m' → m = m') :
    Exactly (titled title r) (Sent title r) := by
  have h1 : ∀ n, dget (updateAll (updateAll [] r.unred) r.headers) n = r.get n := fun n => by
    rw [upd_get _ _ hd.1, upd_get _ _ hd.2]; unfold Rq.get; simp [dget]
  have n1 := nodup_dset _ (cs "Connection") (cs "close") (upd_nodup r.headers _ (upd_nodup r.unred [] (by simp)))
  have h2 : ∀ m v, (m, v) ∈ dset (updateAll (updateAll [] r.unred) r.headers) (cs "Connection") (cs "close") ↔
      (m = cs "Connection" ∧ v = cs "close") ∨ (m ≠ cs "Connection" ∧ r.get m = some v) := fun m v => by
    rw [← mem_dget _ n1, dget_dset, h1]
    by_cases e : cs "Connection" = m
    · rw [if_pos e]; subst e; simp [eq_comm]
    · rw [if_neg e]; simp [Ne.symm e]
  have key : ∀ m v m' v', (m, v) ∈ dset (updateAll (updateAll [] r.unred) r.headers) (cs "Connection") (cs "close") →
      (m', v') ∈ dset (updateAll (updateAll [] r.unred) r.headers) (cs "Connection") (cs "close") → title m = title m' → m = m' := by
    intro m v m' v' h3 h4 e
    rcases (h2 _ _).1 h3 with ⟨rfl, _⟩ | ⟨_, h5⟩ <;> rcases (h2 _ _).1 h4 with ⟨rfl, _⟩ | ⟨_, h6⟩
    · rfl
    · exact (hi m' _ (by rw [h6]; simp) (.inr rfl) e.symm).symm
    · exact hi m _ (by rw [h5]; simp) (.inr rfl) e
    · exact hi m m' (by rw [h5]; simp) (.inl (by rw [h6]; simp)) e
  refine ⟨ren_nodup title _ [] (by simp), fun n v => ?_⟩
  unfold titled
  rw [ren_get title _ [] (by
    rw [show (fun p : T × T => title p.1) = title ∘ Prod.fst from rfl, ← List.map_map]
    refine nodup_map_on title _ n1 fun x hx y hy e => ?_
    obtain ⟨⟨a, b⟩, h3, rfl⟩ := List.mem_map.1 hx; obtain ⟨⟨c, d⟩, h4, rfl⟩ := List.mem_map.1 hy
    exact key a b c d h3 h4 e)]
  simp only [h2, dget, reduceCtorEq, and_false, or_false]
  unfold Sent
  constructor
  · rintro ⟨m, h3, ⟨rfl, h4⟩ | ⟨h4, h5⟩⟩
    · exact .inl ⟨by rw [← h3, ht], h4⟩
    · refine .inr ⟨fun e => h4 (hi m _ (by rw [h5]; simp) (.inr rfl) (by rw [h3, ht, e])), m, h3, h5⟩
  · rintro (⟨rfl, h4⟩ | ⟨h4, m, h5, h6⟩)
    · exact ⟨_, ht, .inl ⟨rfl, h4⟩⟩
    · exact ⟨m, h5, .inr ⟨fun e => h4 (by rw [← h5, e, ht]), h6⟩⟩

theorem ddel_get (d : Hd) (k n v : T) : dget (ddel d k) n = some v ↔ dget d n = some v ∧ n ≠ k := by
  induction d with
  | nil => simp [ddel, dget]
  | cons p d ih =>
    unfold ddel at ih ⊢
    rw [List.filter_cons]
    by_cases e : p.1 = k
    · subst e
      by_cases e2 : p.1 = n
      · subst e2; simp at ih; simp [ih]
      · simp at ih; simp [ih, dget, e2]
    · by_cases e2 : p.1 = n
      · subst e2; simp [dget, e]
      · simp at ih; simp [ih, dget, e, e2]
theorem exact_del {d : Hd} {P : T → T → Prop} (h : Exactly d P) (k : T) : Exactly (ddel d k) (fun n v => P n v ∧ n ≠ k) :=
  ⟨(List.filter_sublist.map _).nodup h.1, fun n v => by rw [ddel_get, h.2]⟩

/-- The headers and the tunnel of the body -/
def parts (title : T → T) (r : Ro) : List Ev × Hd :=
  if r.tunnelHost.getD [] ≠ [] then
    match dget (titled title r.toRq) (cs "Proxy-Authorization") with
    | some v => ([.tunnel (r.tunnelHost.getD []) [(cs "Proxy-Authorization", v)]], ddel (titled title r.toRq) (cs "Proxy-Authorization"))
    | none => ([.tunnel (r.tunnelHost.getD []) []], titled title r.toRq)
  else ([], titled title r.toRq)
theorem doOpen_is (title : T → T) (N : Net) (r : Ro) (h : r.host.getD [] ≠ []) : doOpen title N r =
    let log := [.connect (r.host.getD []), .debuglevel] ++ (parts title r).1 ++ [.request r.method r.selector (parts title r).2 (r.has (cs "Transfer-encoding"))]
    match N.requestFails with
    | some (true, k) => (log ++ [.close], .urlError k)
    | some (false, k) => (log ++ [.close], .raises k)
    | none => match N.responseFails with
      | some k => (log ++ [.getresponse, .close], .raises k)
      | none => (log ++ [.getresponse] ++ (if N.sock then [.sockClose] else []), .response r.fullUrl) := by
  unfold doOpen parts titled
  simp only [h, if_false, Id.run]
  by_cases ht : r.tunnelHost.getD [] = []
  · simp only [ht, ne_eq, not_true, if_false, List.append_nil]
    cases N.requestFails with
    | none => cases N.responseFails <;> rfl
    | some p => obtain ⟨_ | _, k⟩ := p <;> rfl
  · simp only [ht, ne_eq, not_false_iff, if_true]
    cases hd : dget ((dset (updateAll (updateAll [] r.unred) r.headers) (cs "Connection") (cs "close")).foldl (fun d p => dset d (title p.1) p.2) []) (cs "Proxy-Authorization") <;>
    · cases N.requestFails with
      | none => cases N.responseFails <;> rfl
      | some p => obtain ⟨_ | _, k⟩ := p <;> rfl

/-- **`do_open(http_class, req)`**: URLError without a host, and no connection. Else the connection to the
host; for a tunnel, before the request, its host with the header Proxy-Authorization, if there is one,
and no other; the request with the headers `Sent`, for a tunnel without Proxy-Authorization, in chunks
if the request has Transfer-encoding; then the response. An exception closes the connection, and an
OSError of the request becomes a URLError; without one the socket is closed, if there is one. -/
def DoOpenSpec (F : (T → T) → Net → Ro → List Ev × End) : Prop := ∀ title N r, r.Dicts →
  title (cs "Connection") = cs "Connection" →
  (∀ m m', r.get m ≠ none → (r.get m' ≠ none ∨ m' = cs "Connection") → title m = title m' → m = m') →
  (r.host.getD [] = [] → F title N r = ([], .noHost)) ∧
  (r.host.getD [] ≠ [] → ∃ tun sent,
    Exactly sent (fun n v => Sent title r.toRq n v ∧ ¬(r.tunnelHost.getD [] ≠ [] ∧ n = cs "Proxy-Authorization")) ∧
    (r.tunnelHost.getD [] = [] → tun = []) ∧
    (r.tunnelHost.getD [] ≠ [] → ∃ d, tun = [.tunnel (r.tunnelHost.getD []) d] ∧ Exactly d (fun n v => Sent title r.toRq n v ∧ n = cs "Proxy-Authorization")) ∧
    ∃ rest, (F title N r).1 = [.connect (r.host.getD []), .debuglevel] ++ tun ++
        .request r.method r.selector sent (r.has (cs "Transfer-encoding")) :: rest ∧
      (∀ os k, N.requestFails = some (os, k) → rest = [.close] ∧ (F title N r).2 = if os then .urlError k else .raises k) ∧
      (N.requestFails = none → (∀ k, N.responseFails = some k → rest = [.getresponse, .close] ∧ (F title N r).2 = .raises k) ∧
        (N.responseFails = none → rest = .getresponse :: (if N.sock then [.sockClose] else []) ∧ (F title N r).2 = .response r.fullUrl)))

theorem doOpen_spec : DoOpenSpec doOpen := by
  intro title N r hd ht hi
  refine ⟨fun h => by unfold doOpen; simp only [h, if_true]; rfl, fun h => ⟨(parts title r).1, (parts title r).2, ?_, ?_, ?_, ?_⟩⟩
  · have hx := titled_is title r.toRq hd ht hi
    unfold parts
    by_cases h2 : r.tunnelHost.getD [] = []
    · simpa only [h2, ne_eq, not_true, if_false, false_and, not_false_iff, and_true] using hx
    · simp only [h2, ne_eq, not_false_iff, if_true, true_and]
      cases h3 : dget (titled title r.toRq) (cs "Proxy-Authorization") with
      | some v => exact exact_del hx _
      | none =>
        refine ⟨hx.1, fun n v => ⟨fun h4 => ⟨(hx.2 n v).1 h4, ?_⟩, fun h4 => (hx.2 n v).2 h4.1⟩⟩
        rintro rfl; rw [h3] at h4; cases h4
  · intro h2; unfold parts; simp only [h2, ne_eq, not_true, if_false]
  · intro h2
    have hx := titled_is title r.toRq hd ht hi
    unfold parts
    simp only [h2, ne_eq, not_false_iff, if_true]
    cases h3 : dget (titled title r.toRq) (cs "Proxy-Authorization") with
    | some v =>
      refine ⟨_, rfl, by simp, fun n w => ?_⟩
      show _ ↔ Sent title r.toRq n w ∧ _
      rw [← hx.2]
      by_cases e : cs "Proxy-Authorization" = n
      · subst e; simp [dget, h3]
      · simp [dget, e, Ne.symm e]
    | none =>
      refine ⟨_, rfl, by simp, fun n w => ?_⟩
      show _ ↔ Sent title r.toRq n w ∧ _
      rw [← hx.2]
      simp only [dget, reduceCtorEq, false_iff, not_and]
      rintro h4 rfl; rw [h3] at h4; cases h4
  · rw [doOpen_is title N r h]
    cases h2 : N.requestFails with
    | some p =>
      obtain ⟨_ | _, k⟩ := p <;>
        exact ⟨[.close], by simp, fun os k' h3 => by injection h3 with h3; injection h3 with h3 h4; subst h3 h4; exact ⟨rfl, rfl⟩, fun h3 => by cases h3⟩
    | none =>
      cases h3 : N.responseFails with
      | some k => exact ⟨[.getresponse, .close], by simp, (fun _ _ h => by cases h), fun _ => ⟨fun k' h4 => by injection h4 with h4; subst h4; exact ⟨rfl, rfl⟩, fun h => by cases h⟩⟩
      | none => exact ⟨_, by simp only [List.append_assoc, List.cons_append, List.nil_append], (fun _ _ h => by cases h), fun _ => ⟨(fun _ h => by cases h), fun _ => ⟨rfl, rfl⟩⟩⟩

end PyLean.CoreLibs.ValMod.Uq
