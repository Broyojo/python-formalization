import PyLean.CoreLibs.ValMod.Hoare
import PyLean.CoreLibs.NetMod.RqFile

/-! CacheFTPHandler.check_cache of urllib.request on an actual cache -/

namespace PyLean.CoreLibs.ValMod.Cft
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-- An entry of the cache: its key, its connection, and the time at which it has run out -/
structure En where
  key : Nat
  conn : Nat
  till : Int
deriving DecidableEq
/-- The dicts `cache` and `timeout`, `soonest`, and the connections closed so far -/
structure S where
  cache : List (Nat × Nat)
  tmo : List (Nat × Int)
  soon : Int
  closed : List Nat
deriving DecidableEq
/-- The items that the running loop has left are kept beside. -/
abbrev Si := S × List V
def nk (n : Nat) : V := .tup [.name "key", .int n]
def cn (n : Nat) : V := .tup [.name "connection", .int n]
def item (p : Nat × Int) : V := .tup [nk p.1, .int p.2]
def ints (l : List V) : List Int := l.filterMap fun v => match v with | .int i => some i | _ => none
def minE : List Int → Except V Int
  | [] => .error (bad "ValueError" "min() iterable argument is empty")
  | x :: r => .ok (r.foldl (fun a b => if b < a then b else a) x)
def keyErr (n : Nat) : V := .exc "KeyError" [nk n]
def Wck (t mx : Int) : World Si V := { (vW (fun _ _ => none) cmps : World Si V) with
  attr := fun n v s => match n, v with
    | "soonest", .name "self" => (.ok (.int s.1.soon), s)
    | "max_conns", .name "self" => (.ok (.int mx), s)
    | "timeout", .name "self" => (.ok (.name "timeout"), s)
    | "cache", .name "self" => (.ok (.name "cache"), s)
    | _, _ => unmodelled s
  setattr := fun n o v s => match n, o, v with
    | "soonest", .name "self", .int i => (.ok (), ({ s.1 with soon := i }, s.2))
    | _, _, _ => unmodelled s
  call := fun n a s => match n, a with
    | "time.time()", [] => (.ok (.int t), s)
    | "_.items()", [.name "timeout"] => (.ok (.lst (s.1.tmo.map item)), s)
    | "_.values()", [.name "timeout"] => (.ok (.lst (s.1.tmo.map fun p => .int p.2)), s)
    | "list(_)", [.lst l] => (.ok (.lst l), s)
    | "iter(_)", [.lst l] => (.ok (.name "iterator"), (s.1, l))
    | "min(_)", [.lst l] => ((minE (ints l)).map .int, s)
    | "len(_)", [.name "cache"] => (.ok (.int s.1.cache.length), s)
    | "_[_]", [.name "cache", .tup [.name "key", .int k]] => (match s.1.cache.find? (·.1 == k.toNat) with | some p => .ok (cn p.2) | none => .error (keyErr k.toNat), s)
    | "_.close()", [.tup [.name "connection", .int c]] => (.ok .none, ({ s.1 with closed := s.1.closed ++ [c.toNat] }, s.2))
    | "del _[_]", [.name "cache", .tup [.name "key", .int k]] => if s.1.cache.any (·.1 == k.toNat) then (.ok .none, ({ s.1 with cache := s.1.cache.filter (·.1 != k.toNat) }, s.2)) else (.error (keyErr k.toNat), s)
    | "del _[_]", [.name "timeout", .tup [.name "key", .int k]] => if s.1.tmo.any (·.1 == k.toNat) then (.ok .none, ({ s.1 with tmo := s.1.tmo.filter (·.1 != k.toNat) }, s.2)) else (.error (keyErr k.toNat), s)
    | _, _ => unmodelled s
  next := fun v s => match v with
    | .name "iterator" => (match s.2 with | x :: r => (.ok (some x), (s.1, r)) | [] => (.ok none, s))
    | _ => unmodelled s }
/-- Both dicts have the entries `L`, in their order. -/
def mk (L : List En) (s : Int) (closed : List Nat) : S := ⟨L.map fun e => (e.key, e.conn), L.map fun e => (e.key, e.till), s, closed⟩
def checkF (t mx : Int) (L : List En) (s : Int) : Except V V × S := let r := cfCheck (Wck t mx) (L.length + 1) (.name "self") (mk L s [], []); (r.1, r.2.1)

section
variable {U : Type} (W : World U V)
def b1 (self t : V) (_ : V × V) (i30 : V) : M U V ((V × V) ⊕ (V × V)) := do
  let l32 ← unp W 2 i30
  let k' := l32.getD 0 W.none
  let v := l32.getD 1 W.none
  let r33 ← joined (α := Unit) (do
    let c34 ← W.test "_ < _" [v, t]
    if c34 = true then do
      let x35 ← W.attr "cache" self
      let x36 ← W.call "_[_]" [x35, k']
      do_ W "_.close()" [x36]
      let x37 ← W.attr "cache" self
      do_ W "del _[_]" [x37, k']
      let x38 ← W.attr "timeout" self
      do_ W "del _[_]" [x38, k']
      return ()
    else do
      return ())
  return (.inl (k', v))
def b2 (self : V) (_ : V × V) (i14 : V) : M U V ((V × V) ⊕ (V × V)) := do
  let l20 ← unp W 2 i14
  let k' := l20.getD 0 W.none
  let v := l20.getD 1 W.none
  let x22 ← W.attr "soonest" self
  let c21 ← W.test "_ == _" [v, x22]
  if c21 = true then do
    let x23 ← W.attr "cache" self
    do_ W "del _[_]" [x23, k']
    let x24 ← W.attr "timeout" self
    do_ W "del _[_]" [x24, k']
    return (.inr (k', v))
  else do
    return (.inl (k', v))
/-- `self.soonest = min(list(self.timeout.values()))` -/
def soonest {α : Type} (self : V) (k : M U V α) : M U V α := do
  let x3 ← W.attr "timeout" self
  let x4 ← W.call "_.values()" [x3]
  let x5 ← W.call "list(_)" [x4]
  let x6 ← W.call "min(_)" [x5]
  W.setattr "soonest" self x6
  k
def ck' (n : Nat) (self : V) : M U V V := do
  let t ← W.call "time.time()" []
  let r2 ← joined (α := V × V) (do
    let x26 ← W.attr "soonest" self
    let c25 ← W.test "_ <= _" [x26, t]
    if c25 = true then do
      let x27 ← W.attr "timeout" self
      let x28 ← W.call "_.items()" [x27]
      let x29 ← W.call "list(_)" [x28]
      let r31 ← joined (α := V × V) (overE W n x29 (W.none, W.none) (b1 W self t) fun st => st)
      return (r31.1, r31.2)
    else do
      return (W.none, W.none))
  soonest W self do
    let x8 ← W.attr "cache" self
    let x9 ← W.call "len(_)" [x8]
    let x10 ← W.attr "max_conns" self
    let c7 ← W.test "_ == _" [x9, x10]
    if c7 = true then do
      let x11 ← W.attr "timeout" self
      let x12 ← W.call "_.items()" [x11]
      let x13 ← W.call "list(_)" [x12]
      let _ ← joined (α := V × V) (overE W n x13 (r2.1, r2.2) (b2 W self) fun st => st)
      soonest W self (return W.none)
    else do
      return W.none
theorem ck'_is (n : Nat) (self : V) : cfCheck W n self = ck' W n self := rfl
end

theorem del_one {β : Type} (f : En → β) (A : List En) (e : En) (F : List En) (h : ((A ++ e :: F).map En.key).Nodup) : ((A ++ e :: F).map fun x => (x.key, f x)).filter (·.1 != e.key) = (A ++ F).map fun x => (x.key, f x) := by
  rw [List.map_append, List.map_cons, List.nodup_append] at h
  obtain ⟨_, h2, h3⟩ := h
  rw [List.nodup_cons] at h2
  have ha : ∀ x ∈ A, x.key ≠ e.key := fun x hx => h3 _ (List.mem_map_of_mem hx) _ (by simp)
  have hf : ∀ x ∈ F, x.key ≠ e.key := fun x hx he => h2.1 (he ▸ List.mem_map_of_mem hx)
  rw [List.map_append, List.map_cons, List.filter_append, List.filter_cons, if_neg (by simp), List.map_append,
    List.filter_eq_self.2 (by simpa using ha), List.filter_eq_self.2 (by simpa using hf)]
theorem find_one (A : List En) (e : En) (F : List En) (h : ((A ++ e :: F).map En.key).Nodup) : ((A ++ e :: F).map fun x => (x.key, x.conn)).find? (·.1 == e.key) = some (e.key, e.conn) := by
  rw [List.map_append, List.map_cons, List.nodup_append] at h
  have ha : ∀ x ∈ A, x.key ≠ e.key := fun x hx => h.2.2 _ (List.mem_map_of_mem hx) _ (by simp)
  rw [List.map_append, List.find?_append, List.find?_eq_none.2 (by simpa using ha)]; simp
theorem nodup_del (A : List En) (e : En) (F : List En) (h : ((A ++ e :: F).map En.key).Nodup) : ((A ++ F).map En.key).Nodup :=
  (((List.sublist_cons_self e F).append_left A).map _).nodup h
theorem any_one {β : Type} (f : En → β) (A : List En) (e : En) (F : List En) : ((A ++ e :: F).map fun x => (x.key, f x)).any (·.1 == e.key) = true := by simp
theorem dels (t mx : Int) {α : Type} (A : List En) (e : En) (F : List En) (h : ((A ++ e :: F).map En.key).Nodup) (s : Int) (c : List Nat) (l : List V) (k : M Si V α) :
    (do let x37 ← (Wck t mx).attr "cache" (.name "self")
        do_ (Wck t mx) "del _[_]" [x37, nk e.key]
        let x38 ← (Wck t mx).attr "timeout" (.name "self")
        do_ (Wck t mx) "del _[_]" [x38, nk e.key]
        k : M Si V α) (mk (A ++ e :: F) s c, l) = k (mk (A ++ F) s c, l) := by
  have a1 : ∀ s, (Wck t mx).attr "cache" (.name "self") s = (.ok (.name "cache"), s) := fun _ => rfl
  have a2 : ∀ s, (Wck t mx).attr "timeout" (.name "self") s = (.ok (.name "timeout"), s) := fun _ => rfl
  have d1 : do_ (Wck t mx) "del _[_]" [.name "cache", nk e.key] (mk (A ++ e :: F) s c, l) = (.ok (), ({ mk (A ++ e :: F) s c with cache := (mk (A ++ F) s c).cache }, l)) := by
    unfold do_
    rw [bind_run, show (Wck t mx).call "del _[_]" [.name "cache", nk e.key] (mk (A ++ e :: F) s c, l) = if ((A ++ e :: F).map fun x => (x.key, x.conn)).any (·.1 == e.key) then (.ok .none, ({ mk (A ++ e :: F) s c with cache := ((A ++ e :: F).map fun x => (x.key, x.conn)).filter (·.1 != e.key) }, l)) else (.error (keyErr e.key), (mk (A ++ e :: F) s c, l)) from rfl,
      if_pos (any_one En.conn A e F), del_one En.conn A e F h]; rfl
  have d2 : do_ (Wck t mx) "del _[_]" [.name "timeout", nk e.key] ({ mk (A ++ e :: F) s c with cache := (mk (A ++ F) s c).cache }, l) = (.ok (), (mk (A ++ F) s c, l)) := by
    unfold do_
    rw [bind_run, show (Wck t mx).call "del _[_]" [.name "timeout", nk e.key] ({ mk (A ++ e :: F) s c with cache := (mk (A ++ F) s c).cache }, l) = if ((A ++ e :: F).map fun x => (x.key, x.till)).any (·.1 == e.key) then (.ok .none, ({ mk (A ++ e :: F) s c with cache := (mk (A ++ F) s c).cache, tmo := ((A ++ e :: F).map fun x => (x.key, x.till)).filter (·.1 != e.key) }, l)) else (.error (keyErr e.key), ({ mk (A ++ e :: F) s c with cache := (mk (A ++ F) s c).cache }, l)) from rfl,
      if_pos (any_one En.till A e F), del_one En.till A e F h]; rfl
  rw [bind_run, a1]; dsimp only
  rw [bind_run, d1]; dsimp only
  rw [bind_run, a2]; dsimp only
  rw [bind_run, d2]
theorem unp2 (t mx : Int) (e : En) (s : Si) : unp (Wck t mx) 2 (item (e.key, e.till)) s = (.ok [nk e.key, .int e.till], s) := rfl
theorem b1_run (t mx : Int) (st : V × V) (A : List En) (e : En) (F : List En) (h : ((A ++ e :: F).map En.key).Nodup) (s : Int) (c : List Nat) (l : List V) :
    ∃ st', b1 (Wck t mx) (.name "self") (.int t) st (item (e.key, e.till)) (mk (A ++ e :: F) s c, l) = (.ok (.inl st'), if e.till < t then (mk (A ++ F) s (c ++ [e.conn]), l) else (mk (A ++ e :: F) s c, l)) := by
  unfold b1 joined
  have a0 : ∀ s, (Wck t mx).test "_ < _" [.int e.till, .int t] s = (.ok (decide (e.till < t)), s) := fun _ => rfl
  have a1 : ∀ s, (Wck t mx).attr "cache" (.name "self") s = (.ok (.name "cache"), s) := fun _ => rfl
  have a3 : (Wck t mx).call "_[_]" [.name "cache", nk e.key] (mk (A ++ e :: F) s c, l) = (.ok (cn e.conn), (mk (A ++ e :: F) s c, l)) := by
    show ((match ((A ++ e :: F).map fun x => (x.key, x.conn)).find? (·.1 == e.key) with | some p => .ok (cn p.2) | none => .error (keyErr e.key) : Except V V), _) = _
    rw [find_one A e F h]
  have a4 : do_ (Wck t mx) "_.close()" [cn e.conn] (mk (A ++ e :: F) s c, l) = (.ok (), (mk (A ++ e :: F) s (c ++ [e.conn]), l)) := rfl
  rw [bind_run, unp2]; dsimp only
  rw [show ([nk e.key, .int e.till] : List V).getD 0 (Wck t mx).none = nk e.key from rfl, show ([nk e.key, .int e.till] : List V).getD 1 (Wck t mx).none = .int e.till from rfl]
  rw [bind_run, bind_run, a0]; dsimp only
  by_cases h1 : e.till < t
  · rw [if_pos (by simpa using h1), if_pos h1, bind_run, a1]; dsimp only
    rw [bind_run, a3]; dsimp only
    rw [bind_run, a4]; dsimp only
    rw [dels t mx A e F h]; exact ⟨_, rfl⟩
  · rw [if_neg (by simpa using h1), if_neg h1]; exact ⟨_, rfl⟩
theorem b2_run (t mx : Int) (st : V × V) (A : List En) (e : En) (F : List En) (h : ((A ++ e :: F).map En.key).Nodup) (s : Int) (c : List Nat) (l : List V) :
    ∃ st', b2 (Wck t mx) (.name "self") st (item (e.key, e.till)) (mk (A ++ e :: F) s c, l) = if e.till = s then (.ok (.inr st'), (mk (A ++ F) s c, l)) else (.ok (.inl st'), (mk (A ++ e :: F) s c, l)) := by
  unfold b2
  have a0 : (Wck t mx).attr "soonest" (.name "self") (mk (A ++ e :: F) s c, l) = (.ok (.int s), (mk (A ++ e :: F) s c, l)) := rfl
  have a1 : ∀ x, (Wck t mx).test "_ == _" [.int e.till, .int s] x = (.ok (e.till == s), x) := fun _ => rfl
  rw [bind_run, unp2]; dsimp only
  rw [show ([nk e.key, .int e.till] : List V).getD 0 (Wck t mx).none = nk e.key from rfl, show ([nk e.key, .int e.till] : List V).getD 1 (Wck t mx).none = .int e.till from rfl]
  rw [bind_run, a0]; dsimp only
  rw [bind_run, a1]; dsimp only
  by_cases h1 : e.till = s
  · rw [if_pos (by simpa using h1)]
    refine ⟨(nk e.key, .int e.till), ?_⟩
    rw [if_pos h1, dels t mx A e F h]; rfl
  · rw [if_neg (by simpa using h1)]
    refine ⟨(nk e.key, .int e.till), ?_⟩
    rw [if_neg h1]; rfl

theorem loop1 (t mx : Int) (L : List En) (h : (L.map En.key).Nodup) (s : Int) (b : V × V) :
    ∃ st l, overE (Wck t mx) (L.length + 1) (.lst (L.map fun e => item (e.key, e.till))) b (b1 (Wck t mx) (.name "self") (.int t)) (fun st => st) (mk L s [], []) = (.ok st, (mk (L.filter fun e => decide (t ≤ e.till)) s ((L.filter fun e => decide (e.till < t)).map En.conn), l)) := by
  have := for_rel (γ := V × V) (Wck t mx) (.lst (L.map fun e => item (e.key, e.till))) (.name "iterator") (mk L s [], []) (fun xs (g : S) => (g, xs)) (L.map fun e => item (e.key, e.till)) (mk L s []) rfl (fun _ _ _ => rfl) (fun _ => rfl)
    (b1 (Wck t mx) (.name "self") (.int t)) (fun st => st)
    (fun xs _ g => ∃ A F c, xs = F.map (fun e => item (e.key, e.till)) ∧ g = mk (A ++ F) s c ∧ ((A ++ F).map En.key).Nodup ∧ A ++ F.filter (fun e => decide (t ≤ e.till)) = L.filter (fun e => decide (t ≤ e.till)) ∧ c ++ (F.filter fun e => decide (e.till < t)).map En.conn = (L.filter fun e => decide (e.till < t)).map En.conn)
    (fun r s' => ∃ st l, r = .ok st ∧ s' = (mk (L.filter fun e => decide (t ≤ e.till)) s ((L.filter fun e => decide (e.till < t)).map En.conn), l))
    (fun b g x r ⟨A, F, c, h1, h2, h3, h4, h5⟩ => by
      cases F with
      | nil => cases h1
      | cons e F =>
        injection h1 with h1 h6; subst h1; subst h6; subst h2
        obtain ⟨st', h7⟩ := b1_run t mx b A e F h3 s c (F.map fun e => item (e.key, e.till))
        rw [h7]
        by_cases h8 : e.till < t
        · rw [if_pos h8]
          rw [List.filter_cons, if_neg (by simp; omega)] at h4
          rw [List.filter_cons, if_pos (by simpa using h8)] at h5
          exact ⟨_, rfl, A, F, _, rfl, rfl, nodup_del A e F h3, h4, by simpa using h5⟩
        · rw [if_neg h8]
          rw [List.filter_cons, if_pos (by simp; omega)] at h4
          rw [List.filter_cons, if_neg (by simpa using h8)] at h5
          exact ⟨_, rfl, A ++ [e], F, c, rfl, by simp, by simpa using h3, by simpa using h4, h5⟩)
    (fun b g ⟨A, F, c, h1, h2, _, h4, h5⟩ => by
      cases F with
      | nil => simp at h4 h5; subst h4; subst h5; subst h2; exact ⟨b, [], rfl, by simp⟩
      | cons _ _ => cases h1)
    (L.length + 1) (by simp) b ⟨[], L, [], rfl, rfl, h, rfl, rfl⟩
  obtain ⟨st, l, h1, h2⟩ := this
  exact ⟨st, l, Prod.ext h1 h2⟩
theorem loop2 (t mx : Int) (n : Nat) (L : List En) (hn : L.length < n) (h : (L.map En.key).Nodup) (s : Int) (hs : ∃ e ∈ L, e.till = s) (c : List Nat) (b : V × V) (l0 : List V) :
    ∃ st l A e F, L = A ++ e :: F ∧ e.till = s ∧ (∀ q ∈ A, q.till ≠ s) ∧ overE (Wck t mx) n (.lst (L.map fun e => item (e.key, e.till))) b (b2 (Wck t mx) (.name "self")) (fun st => st) (mk L s c, l0) = (.ok st, (mk (A ++ F) s c, l)) := by
  have := for_rel (γ := V × V) (Wck t mx) (.lst (L.map fun e => item (e.key, e.till))) (.name "iterator") (mk L s c, l0) (fun xs (g : S) => (g, xs)) (L.map fun e => item (e.key, e.till)) (mk L s c) rfl (fun _ _ _ => rfl) (fun _ => rfl)
    (b2 (Wck t mx) (.name "self")) (fun st => st)
    (fun xs _ g => ∃ A F, xs = F.map (fun e => item (e.key, e.till)) ∧ g = mk L s c ∧ L = A ++ F ∧ ∀ q ∈ A, q.till ≠ s)
    (fun r s' => ∃ st l A e F, L = A ++ e :: F ∧ e.till = s ∧ (∀ q ∈ A, q.till ≠ s) ∧ r = .ok st ∧ s' = (mk (A ++ F) s c, l))
    (fun b g x r ⟨A, F, h1, h2, h3, h4⟩ => by
      cases F with
      | nil => cases h1
      | cons e F =>
        injection h1 with h1 h6; subst h1; subst h6; subst h2; subst h3
        obtain ⟨st', h7⟩ := b2_run t mx b A e F h s c (F.map fun e => item (e.key, e.till))
        rw [h7]
        by_cases h8 : e.till = s
        · rw [if_pos h8]; exact ⟨_, _, A, e, F, rfl, h8, h4, rfl, rfl⟩
        · rw [if_neg h8]
          refine ⟨_, rfl, A ++ [e], F, rfl, rfl, by simp, fun q hq => ?_⟩
          rcases List.mem_append.1 hq with hq | hq
          · exact h4 q hq
          · rw [List.mem_singleton.1 hq]; exact h8)
    (fun b g ⟨A, F, h1, h2, h3, h4⟩ => by
      cases F with
      | nil => obtain ⟨e, he, h5⟩ := hs; rw [h3, List.append_nil] at he; exact absurd h5 (h4 e he)
      | cons _ _ => cases h1)
    n (by simpa using hn) b ⟨[], L, rfl, rfl, rfl, by simp⟩
  obtain ⟨st, l, A, e, F, h1, h2, h3, h4, h5⟩ := this
  exact ⟨st, l, A, e, F, h1, h2, h3, Prod.ext h4 h5⟩

/-- `m` is the first of the times. -/
def IsMin (m : Int) (R : List En) : Prop := (∃ e ∈ R, e.till = m) ∧ ∀ e ∈ R, m ≤ e.till
def noMin : V := bad "ValueError" "min() iterable argument is empty"
/-- The entries whose time is past are closed and taken out, if `soonest` is past. If that leaves none, a ValueError. If the number of the others is `max_conns`, the first of those with the earliest time is taken out too, without a close, and a ValueError if it was the only one. `soonest` is then the earliest time that is left. -/
def CheckLaw (f : Int → Int → List En → Int → Except V V × S) : Prop := ∀ t mx L s, (L.map En.key).Nodup →
  let R := if s ≤ t then L.filter fun e => decide (t ≤ e.till) else L
  let c := if s ≤ t then (L.filter fun e => decide (e.till < t)).map En.conn else []
  (R = [] → f t mx L s = (.error noMin, mk [] s c)) ∧
  (R ≠ [] → ∃ m, IsMin m R ∧
    ((R.length : Int) ≠ mx → f t mx L s = (.ok .none, mk R m c)) ∧
    ((R.length : Int) = mx → ∃ A e B, R = A ++ e :: B ∧ e.till = m ∧ (∀ q ∈ A, m < q.till) ∧
      (A ++ B = [] → f t mx L s = (.error noMin, mk [] m c)) ∧
      (A ++ B ≠ [] → ∃ m', IsMin m' (A ++ B) ∧ f t mx L s = (.ok .none, mk (A ++ B) m' c))))

theorem foldmin : ∀ (r : List Int) (x : Int), let m := r.foldl (fun a b => if b < a then b else a) x; m ∈ x :: r ∧ ∀ y ∈ x :: r, m ≤ y
  | [], x => by simp
  | b :: r, x => by
    dsimp only
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldmin r (if b < x then b else x)
    generalize List.foldl _ _ r = m at h1 h2 ⊢
    have h3 := h2 _ (List.mem_cons_self ..)
    refine ⟨?_, ?_⟩
    · rcases List.mem_cons.1 h1 with h1 | h1
      · split at h1 <;> simp [h1]
      · simp [h1]
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · split at h3 <;> omega
      · rcases List.mem_cons.1 hy with rfl | hy
        · split at h3 <;> omega
        · exact h2 y (by simp [hy])
theorem ints_map (R : List En) : ints ((R.map fun e => (e.key, e.till)).map fun p => V.int p.2) = R.map En.till := by
  induction R with
  | nil => rfl
  | cons e R ih => rw [List.map_cons, List.map_cons, List.map_cons, ← ih]; rfl
theorem soon_run (t mx : Int) {α : Type} (R : List En) (s : Int) (c : List Nat) (l : List V) (k : M Si V α) :
    (R = [] ∧ soonest (Wck t mx) (.name "self") k (mk R s c, l) = (.error noMin, (mk [] s c, l))) ∨ (R ≠ [] ∧ ∃ m, IsMin m R ∧ soonest (Wck t mx) (.name "self") k (mk R s c, l) = k (mk R m c, l)) := by
  have a1 : ∀ s, (Wck t mx).attr "timeout" (.name "self") s = (.ok (.name "timeout"), s) := fun _ => rfl
  have a2 : (Wck t mx).call "_.values()" [.name "timeout"] (mk R s c, l) = (.ok (.lst ((R.map fun e => (e.key, e.till)).map fun p => .int p.2)), (mk R s c, l)) := rfl
  have a3 : ∀ x s, (Wck t mx).call "list(_)" [.lst x] s = (.ok (.lst x), s) := fun _ _ => rfl
  have a4 : ∀ x s, (Wck t mx).call "min(_)" [.lst x] s = ((minE (ints x)).map .int, s) := fun _ _ => rfl
  unfold soonest
  simp only [bind_run, a1, a2, a3, a4, ints_map]
  cases R with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons e R =>
    refine .inr ⟨by simp, _, ?_, rfl⟩
    have := foldmin (R.map En.till) e.till
    rw [← List.map_cons] at this
    exact ⟨by obtain ⟨q, h1, h2⟩ := List.mem_map.1 this.1; exact ⟨q, h1, h2⟩, fun q hq => this.2 _ (List.mem_map_of_mem hq)⟩
theorem ck_is (t mx : Int) (n : Nat) (R : List En) (hn : R.length < n) (h : (R.map En.key).Nodup) (s : Int) (c : List Nat) (l : List V) (r2 : V × V) (f : Except V V × S)
    (hf : f = (let r := (soonest (Wck t mx) (.name "self") do
      let x8 ← (Wck t mx).attr "cache" (.name "self")
      let x9 ← (Wck t mx).call "len(_)" [x8]
      let x10 ← (Wck t mx).attr "max_conns" (.name "self")
      let c7 ← (Wck t mx).test "_ == _" [x9, x10]
      if c7 = true then do
        let x11 ← (Wck t mx).attr "timeout" (.name "self")
        let x12 ← (Wck t mx).call "_.items()" [x11]
        let x13 ← (Wck t mx).call "list(_)" [x12]
        let _ ← joined (α := V × V) (overE (Wck t mx) n x13 (r2.1, r2.2) (b2 (Wck t mx) (.name "self")) fun st => st)
        soonest (Wck t mx) (.name "self") (return (Wck t mx).none)
      else do
        return (Wck t mx).none) (mk R s c, l); (r.1, r.2.1))) :
    (R = [] → f = (.error noMin, mk [] s c)) ∧
    (R ≠ [] → ∃ m, IsMin m R ∧
      ((R.length : Int) ≠ mx → f = (.ok .none, mk R m c)) ∧
      ((R.length : Int) = mx → ∃ A e B, R = A ++ e :: B ∧ e.till = m ∧ (∀ q ∈ A, m < q.till) ∧
        (A ++ B = [] → f = (.error noMin, mk [] m c)) ∧
        (A ++ B ≠ [] → ∃ m', IsMin m' (A ++ B) ∧ f = (.ok .none, mk (A ++ B) m' c)))) := by
  dsimp only at hf
  rcases soon_run t mx R s c l (do
      let x8 ← (Wck t mx).attr "cache" (.name "self")
      let x9 ← (Wck t mx).call "len(_)" [x8]
      let x10 ← (Wck t mx).attr "max_conns" (.name "self")
      let c7 ← (Wck t mx).test "_ == _" [x9, x10]
      if c7 = true then do
        let x11 ← (Wck t mx).attr "timeout" (.name "self")
        let x12 ← (Wck t mx).call "_.items()" [x11]
        let x13 ← (Wck t mx).call "list(_)" [x12]
        let _ ← joined (α := V × V) (overE (Wck t mx) n x13 (r2.1, r2.2) (b2 (Wck t mx) (.name "self")) fun st => st)
        soonest (Wck t mx) (.name "self") (return (Wck t mx).none)
      else do
        return (Wck t mx).none : M Si V V) with ⟨h1, h2⟩ | ⟨h1, m, h2, h3⟩
  · rw [h2] at hf
    exact ⟨fun _ => hf, fun h3 => absurd h1 h3⟩
  · rw [h3] at hf
    refine ⟨fun h4 => absurd h4 h1, fun _ => ⟨m, h2, ?_⟩⟩
    have a1 : ∀ s, (Wck t mx).attr "cache" (.name "self") s = (.ok (.name "cache"), s) := fun _ => rfl
    have a2 : (Wck t mx).call "len(_)" [.name "cache"] (mk R m c, l) = (.ok (.int R.length), (mk R m c, l)) := by
      show (Except.ok (V.int ((R.map fun e => (e.key, e.conn)).length : Nat)), _) = _; rw [List.length_map]
    have a3 : ∀ s, (Wck t mx).attr "max_conns" (.name "self") s = (.ok (.int mx), s) := fun _ => rfl
    have a4 : ∀ s, (Wck t mx).test "_ == _" [.int R.length, .int mx] s = (.ok ((R.length : Int) == mx), s) := fun _ => rfl
    rw [bind_run, a1] at hf; dsimp only at hf
    rw [bind_run, a2] at hf; dsimp only at hf
    rw [bind_run, a3] at hf; dsimp only at hf
    rw [bind_run, a4] at hf; dsimp only at hf
    refine ⟨fun h4 => ?_, fun h4 => ?_⟩
    · rw [if_neg (by simpa using h4)] at hf; exact hf
    · rw [if_pos (by simpa using h4)] at hf
      have a5 : ∀ s, (Wck t mx).attr "timeout" (.name "self") s = (.ok (.name "timeout"), s) := fun _ => rfl
      have a6 : (Wck t mx).call "_.items()" [.name "timeout"] (mk R m c, l) = (.ok (.lst (R.map fun e => item (e.key, e.till))), (mk R m c, l)) := by
        show (Except.ok (V.lst ((R.map fun e => (e.key, e.till)).map item)), _) = _; rw [List.map_map]; rfl
      have a7 : ∀ x s, (Wck t mx).call "list(_)" [.lst x] s = (.ok (.lst x), s) := fun _ _ => rfl
      rw [bind_run, a5] at hf; dsimp only at hf
      rw [bind_run, a6] at hf; dsimp only at hf
      rw [bind_run, a7] at hf; dsimp only at hf
      obtain ⟨st, l', A, e, B, k1, k2, k3, k4⟩ := loop2 t mx n R hn h m h2.1 c (r2.1, r2.2) l
      unfold joined at hf
      rw [bind_run, k4] at hf; dsimp only at hf
      refine ⟨A, e, B, k1, k2, fun q hq => ?_, ?_⟩
      · have := h2.2 q (by rw [k1]; simp [hq]); have := k3 q hq; omega
      · rcases soon_run t mx (A ++ B) m c l' (return (Wck t mx).none : M Si V V) with ⟨j1, j2⟩ | ⟨j1, m', j2, j3⟩
        · rw [j2] at hf; exact ⟨fun _ => hf, fun j3 => absurd j1 j3⟩
        · rw [j3] at hf; exact ⟨fun j4 => absurd j4 j1, fun _ => ⟨m', j2, hf⟩⟩
theorem checkLaw_proven : CheckLaw checkF := by
  intro t mx L s h
  dsimp only
  have a1 : ∀ s, (Wck t mx).call "time.time()" [] s = (.ok (.int t), s) := fun _ => rfl
  have a2 : (Wck t mx).attr "soonest" (.name "self") (mk L s [], []) = (.ok (.int s), (mk L s [], [])) := rfl
  have a3 : ∀ x, (Wck t mx).test "_ <= _" [.int s, .int t] x = (.ok (decide (s ≤ t)), x) := fun _ => rfl
  by_cases h1 : s ≤ t
  · rw [if_pos h1, if_pos h1]
    obtain ⟨st, l, h2⟩ := loop1 t mx L h s ((Wck t mx).none, (Wck t mx).none)
    refine ck_is t mx (L.length + 1) _ (Nat.lt_succ_of_le (List.length_filter_le _ _)) ((List.filter_sublist.map _).nodup h) s _ l (st.1, st.2) _ ?_
    unfold checkF; rw [ck'_is]; unfold ck' joined
    have a5 : ∀ s, (Wck t mx).attr "timeout" (.name "self") s = (.ok (.name "timeout"), s) := fun _ => rfl
    have a6 : (Wck t mx).call "_.items()" [.name "timeout"] (mk L s [], []) = (.ok (.lst (L.map fun e => item (e.key, e.till))), (mk L s [], [])) := by
      show (Except.ok (V.lst ((L.map fun e => (e.key, e.till)).map item)), _) = _; rw [List.map_map]; rfl
    have a7 : ∀ x s, (Wck t mx).call "list(_)" [.lst x] s = (.ok (.lst x), s) := fun _ _ => rfl
    rw [bind_run, a1]; dsimp only
    rw [bind_run, bind_run, a2]; dsimp only
    rw [bind_run, a3]; dsimp only
    rw [if_pos (by simpa using h1), bind_run, a5]; dsimp only
    rw [bind_run, a6]; dsimp only
    rw [bind_run, a7]; dsimp only
    rw [bind_run, h2]; rfl
  · rw [if_neg h1, if_neg h1]
    refine ck_is t mx (L.length + 1) L (by simp) h s [] [] ((Wck t mx).none, (Wck t mx).none) _ ?_
    unfold checkF; rw [ck'_is]; unfold ck' joined
    rw [bind_run, a1]; dsimp only
    rw [bind_run, bind_run, a2]; dsimp only
    rw [bind_run, a3]; dsimp only
    rw [if_neg (by simpa using h1)]; rfl

/-- What a handler that has just put in a connection needs: with an entry that has not run out, no exception. -/
def CheckNoExc : Prop := ∀ t mx L s, (L.map En.key).Nodup → (∃ e ∈ L, t ≤ e.till) → ∃ v, (checkF t mx L s).1 = .ok v
/-- One connection, with `setMaxConns(1)` -/
theorem checkNoExc_refuted : ¬CheckNoExc := by
  intro h
  obtain ⟨v, h⟩ := h 0 1 [⟨0, 0, 60⟩] 0 (by decide) ⟨⟨0, 0, 60⟩, by simp, by decide⟩
  have : (match (checkF 0 1 [⟨0, 0, 60⟩] 0).1 with | .ok _ => true | .error _ => false) = false := by decide +kernel
  rw [h] at this; cases this

/-- takes an entry out only when there are more than `max_conns` -/
def ck_w1 (t mx : Int) (L : List En) (s : Int) : Except V V × S := checkF t (mx + 1) L s
/-- an entry whose time is now has run out -/
def ck_w2 (t mx : Int) (L : List En) (s : Int) : Except V V × S := checkF (t + 1) mx L s
/-- takes out the last of the entries with the earliest time -/
def ck_w3 (t mx : Int) (L : List En) (s : Int) : Except V V × S := let r := checkF t mx L.reverse s; (r.1, { r.2 with cache := r.2.cache.reverse, tmo := r.2.tmo.reverse, closed := r.2.closed.reverse })
/-- does not close what has run out -/
def ck_w4 (t mx : Int) (L : List En) (s : Int) : Except V V × S := let r := checkF t mx L s; (r.1, { r.2 with closed := [] })
theorem ck_len (f : Int → Int → List En → Int → Except V V × S) (hf : CheckLaw f) (L : List En) (h : (L.map En.key).Nodup) (t mx s : Int) (hs : t < s) (hm : (L.length : Int) ≠ mx) (hL : L ≠ []) : (f t mx L s).2.cache.length = L.length := by
  have := hf t mx L s h
  dsimp only at this
  rw [if_neg (by omega)] at this
  obtain ⟨m, _, h2, _⟩ := this.2 hL
  rw [h2 hm]; simp [mk]
theorem ck_w1_no : ¬CheckLaw ck_w1 := fun hf => by
  have := ck_len _ hf [⟨0, 0, 5⟩, ⟨1, 1, 6⟩] (by decide) 0 1 5 (by decide) (by decide) (by decide)
  revert this; decide +kernel
theorem ck_w2_no : ¬CheckLaw ck_w2 := fun hf => by
  obtain ⟨m, _, h, _⟩ := (hf 0 9 [⟨0, 0, 0⟩, ⟨1, 1, 6⟩] 0 (by decide)).2 (by decide)
  have := congrArg (fun r => r.2.cache.length) (h (by decide))
  revert this; dsimp only [mk]; decide +kernel
theorem ck_w3_no : ¬CheckLaw ck_w3 := fun hf => by
  obtain ⟨m, _, _, h⟩ := (hf 0 2 [⟨0, 0, 5⟩, ⟨1, 1, 5⟩] 5 (by decide)).2 (by decide)
  obtain ⟨A, e, B, h1, h2, h3, _, h4⟩ := h (by decide)
  rw [if_neg (by decide)] at h1
  match A, h1, h3, h4 with
  | [], h1, _, h4 =>
    injection h1 with h1 h5; subst h1; subst h5
    obtain ⟨m', _, h6⟩ := h4 (by simp)
    have := congrArg (fun r => r.2.cache) h6
    revert this; dsimp only [mk]; decide +kernel
  | a :: A, h1, h3, _ =>
    injection h1 with h1 h5
    have h6 := h3 a (by simp)
    have h7 : e ∈ [(⟨1, 1, 5⟩ : En)] := by rw [h5]; simp
    rw [List.mem_singleton.1 h7] at h2; rw [← h1] at h6; dsimp only at h2 h6; omega
theorem ck_w4_no : ¬CheckLaw ck_w4 := fun hf => by
  obtain ⟨m, _, h, _⟩ := (hf 3 9 [⟨0, 0, 0⟩, ⟨1, 1, 6⟩] 0 (by decide)).2 (by decide)
  have := congrArg (fun r => r.2.closed) (h (by decide))
  revert this; dsimp only [mk]; decide +kernel
/-- The law of the body itself -/
def CheckReal : Prop := CheckLaw checkF
theorem checkReal_proven : CheckReal := checkLaw_proven
end PyLean.CoreLibs.ValMod.Cft
