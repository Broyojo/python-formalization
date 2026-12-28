import PyLean.CoreLibs.ValMod.Words2
import PyLean.CoreLibs.NetMod.CjJar
import PyLean.CoreLibs.NetMod.CjCookie

/-! The cookies of a jar: `deepvalues`, the methods that look at all cookies, and the texts, Lib/http/cookiejar.py:828-840, 1241-1253, 1286-1309, 1769-1786 -/

namespace PyLean.CoreLibs.ValMod.Ja

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open Wo (joinT)

/-! ### deepvalues -/

/-- The items that are left, and what was yielded -/
structure Dv where
  todo : List V
  out : List V
def valsOf (l : List (V × V)) : List V := l.map Prod.snd
def dvT (rec : V → Except V V) (n : String) (a : List V) : Option (M Dv V V) := match n, a with
  | "_.values()", [.dct l] => some (pure (.lst (valsOf l)))
  | "list(_)", [.lst l] => some (pure (.lst l))
  | "iter(_)", [.lst l] => some fun s => (.ok (.name "it"), { s with todo := l })
  | "deepvalues(_)", [v] => some fun s => (rec v, s)
  | "yield from _", [.lst l] => some fun s => (.ok .none, { s with out := s.out ++ l })
  | "yield _", [v] => some fun s => (.ok .none, { s with out := s.out ++ [v] })
  | _, _ => none
/-- `obj.items`: a dict has it, an object of which the model knows the attributes only if it is one of them -/
def dvA (n : String) (v : V) : M Dv V V := match n, v with
  | "items", .dct _ => pure (.name "items")
  | "items", .obj c l => match look "items" l with | some v => pure v | none => raise (.exc "AttributeError" [.str (cs ("'" ++ c ++ "' object has no attribute 'items'"))])
  | _, _ => unmodelled
def Wdv (rec : V → Except V V) : World Dv V := { vW (dvT rec) cmps with
  attr := dvA, next := fun _ s => match s.todo with | x :: r => (.ok (some x), { s with todo := r }) | [] => (.ok none, s) }
def doneV (r : R Dv) : Except V V := match r with | (.ok _, s) => .ok (.lst s.out) | (.error e, _) => .error e
/-- `list(deepvalues(v))`, with a call of itself by the same body: at most `k` calls inside each other, and `n` passes of a loop -/
def deepV (n : Nat) : Nat → V → Except V V
  | 0, _ => .error (.exc "unmodelled" [])
  | k + 1, v => doneV (deepvalues (Wdv (deepV n k)) n v ⟨[], []⟩)
/-- An object that is no dict and has no `items` -/
def Leaf : V → Prop | .obj _ l => look "items" l = none | _ => False
/-- What a dict of dicts holds, from the left: a value that is a dict gives what it holds. -/
inductive Holds : List (V × V) → List V → Prop
  | nil : Holds [] []
  | leaf {k v : V} {r : List (V × V)} {o : List V} (h1 : Leaf v) (h : Holds r o) : Holds ((k, v) :: r) (v :: o)
  | node {k : V} {m r : List (V × V)} {o1 o : List V} (h1 : Holds m o1) (h : Holds r o) : Holds ((k, .dct m) :: r) (o1 ++ o)
/-- One dict, if the calls for the dicts in it give what they hold -/
theorem deep_one (n : Nat) (rec : V → Except V V) (l : List (V × V)) (o : List V) (hl : l.length < n) (h : Holds l o) (hr : ∀ (k : V) (m : List (V × V)) (o1 : List V), (k, V.dct m) ∈ l → Holds m o1 → rec (V.dct m) = .ok (V.lst o1)) :
    ∃ s, deepvalues (Wdv rec) n (.dct l) ⟨[], []⟩ = (.ok .none, s) ∧ s.out = o := by
  have a1 : ∀ s, (Wdv rec).call "_.values()" [.dct l] s = (.ok (.lst (valsOf l)), s) := fun _ => rfl
  have a2 : ∀ x s, (Wdv rec).call "list(_)" [.lst x] s = (.ok (.lst x), s) := fun _ _ => rfl
  have a3 : ∀ v s, (Wdv rec).call "deepvalues(_)" [v] s = (rec v, s) := fun _ _ => rfl
  have a4 : ∀ x s, (Wdv rec).call "yield from _" [.lst x] s = (.ok .none, { s with out := s.out ++ x }) := fun _ _ => rfl
  have a5 : ∀ x s, (Wdv rec).call "yield _" [x] s = (.ok .none, { s with out := s.out ++ [x] }) := fun _ _ => rfl
  have a6 : ∀ m s, (Wdv rec).attr "items" (.dct m) s = (.ok (.name "items"), s) := fun _ _ => rfl
  have a7 : ∀ b s, (Wdv rec).truth (.bool b) s = (.ok b, s) := fun _ _ => rfl
  unfold deepvalues
  simp only [bind_run, a1, a2, joined]
  generalize hR : overE (Wdv rec) n _ _ _ _ _ = R
  have key : ∃ v, R.1 = .ok v ∧ R.2.out = o := by
    rw [← hR]
    refine for_rel (G := List V) (Wdv rec) (.lst (valsOf l)) (.name "it") ⟨[], []⟩ (fun l g => ⟨l, g⟩) (valsOf l) [] rfl (fun _ _ _ => rfl) (fun _ => rfl) _ _
      (fun x _ g => ∃ r o', x = valsOf r ∧ (∀ p ∈ r, p ∈ l) ∧ Holds r o' ∧ g ++ o' = o) (fun (r : Except V V) (s : Dv) => ∃ v, r = .ok v ∧ s.out = o) ?_ ?_ n (by simpa [valsOf] using hl) (V.dct l) ⟨l, o, rfl, fun _ h => h, h, rfl⟩
    · rintro _ g x r ⟨r0, o', h1, h2, h3, h4⟩
      cases h3 with
      | nil => cases h1
      | @leaf k v r1 o2 hv h3 =>
        injection h1 with h1 h5; subst h1 h5
        cases x with
        | obj c at' =>
          have a8 : ∀ s, (Wdv rec).attr "items" (.obj c at') s = (.error (.exc "AttributeError" [.str (cs ("'" ++ c ++ "' object has no attribute 'items'"))]), s) := by
            intro s
            have e : look "items" at' = none := hv
            have e2 : dvA "items" (.obj c at') = raise (.exc "AttributeError" [.str (cs ("'" ++ c ++ "' object has no attribute 'items'"))]) := by rw [dvA, e]
            show dvA "items" (.obj c at') s = _; rw [e2]; rfl
          have a9 : ∀ t, (Wdv rec).isExc "AttributeError" (.exc "AttributeError" [.str t]) = true := fun _ => rfl
          simp only [bind_run, catchX_run, a8, a9, ite_true, pure_run, a7, Bool.not_false, a5, do_, Bool.false_eq_true, ite_false,
            show (Wdv rec).bool false = .bool false from rfl]
          exact ⟨_, rfl, r1, o2, rfl, fun p hp => h2 p (by simp [hp]), h3, by simpa using h4⟩
        | _ => exact absurd hv id
      | @node k m r1 o1 o2 hm h3 =>
        injection h1 with h1 h5; subst h1 h5
        simp only [bind_run, catchX_run, a6, pure_run, a7, ite_true, a3, hr k m o1 (h2 _ (by simp)) hm, a4, do_, Bool.not_true, Bool.false_eq_true, ite_false,
          show (Wdv rec).bool true = .bool true from rfl, show (Wdv rec).bool false = .bool false from rfl]
        exact ⟨_, rfl, r1, o2, rfl, fun p hp => h2 p (by simp [hp]), h3, by simpa using h4⟩
    · rintro v g ⟨r0, o', h1, h2, h3, h4⟩
      cases h3 with
      | nil => exact ⟨v, rfl, by simpa using h4⟩
      | leaf _ _ => cases h1
      | node _ _ => cases h1
  rcases R with ⟨r, s⟩
  obtain ⟨v, h1, h2⟩ := key
  dsimp only at h1; subst h1
  exact ⟨s, rfl, h2⟩
theorem holds_one {l : List (V × V)} {o o' : List V} (h : Holds l o) (h' : Holds l o') : o = o' := by
  induction h generalizing o' with
  | nil => cases h'; rfl
  | leaf h1 h ih => cases h' with | leaf h2 h3 => rw [ih h3] | node h2 h3 => exact absurd h1 id
  | node h1 h ih1 ih => cases h' with | leaf h2 h3 => exact absurd h2 id | node h2 h3 => rw [ih1 h2, ih h3]
/-- All dicts, however deep -/
theorem deep_v (l : List (V × V)) (o : List V) (h : Holds l o) : ∃ N, ∀ k n, N ≤ k → N ≤ n → deepV n k (.dct l) = .ok (.lst o) := by
  have key : ∀ l o, Holds l o → ∃ N, ∀ k n, N ≤ k → N ≤ n → l.length < N ∧ ∀ (k' : V) (m : List (V × V)) (o1 : List V), (k', V.dct m) ∈ l → Holds m o1 → deepV n k (.dct m) = .ok (.lst o1) := by
    intro l o h
    induction h with
    | nil => exact ⟨1, fun k n _ _ => ⟨by simp, fun _ _ _ h => by simp at h⟩⟩
    | @leaf k0 v r o hv h ih =>
      obtain ⟨N, ih⟩ := ih
      refine ⟨N + 1, fun k n hk hn => ⟨by have := (ih k n (by omega) (by omega)).1; simpa using this, fun k' m o1 hm ho => ?_⟩⟩
      rcases List.mem_cons.1 hm with e | e
      · injection e with _ e; subst e; exact absurd hv id
      · exact (ih k n (by omega) (by omega)).2 k' m o1 e ho
    | @node k0 m r o1 o h1 h ih1 ih =>
      obtain ⟨N, ih⟩ := ih
      obtain ⟨N1, ih1⟩ := ih1
      refine ⟨N + N1 + 1, fun k n hk hn => ⟨by have := (ih k n (by omega) (by omega)).1; simp; omega, fun k' m' o1' hm ho => ?_⟩⟩
      rcases List.mem_cons.1 hm with e | e
      · injection e with _ e; injection e with e; subst e
        cases holds_one h1 ho
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        obtain ⟨g1, g2⟩ := ih1 k n (by omega) (by omega)
        obtain ⟨s, g3, g4⟩ := deep_one n (deepV n k) m' o1 (by omega) h1 g2
        show doneV _ = _
        rw [g3]; show Except.ok (V.lst s.out) = _; rw [g4]
      · exact (ih k n (by omega) (by omega)).2 k' m' o1' e ho
  obtain ⟨N, hN⟩ := key l o h
  refine ⟨N + 1, fun k n hk hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨g1, g2⟩ := hN k n (by omega) (by omega)
  obtain ⟨s, g3, g4⟩ := deep_one n (deepV n k) l o (by omega) h g2
  show doneV _ = _
  rw [g3]; show Except.ok (V.lst s.out) = _; rw [g4]

/-! ### The jar -/

/-- A cookie: any values of its attributes -/
structure Kook where
  cls : T := cs "Cookie"
  version : V
  name : V
  value : V
  port : V
  portSpec : V
  domain : V
  domainSpec : V
  domainDot : V
  path : V
  pathSpec : V
  secure : V
  expires : V
  discard : V
  comment : V
  commentUrl : V
  rest : V
  rfc : V
def typeV (c : T) : V := .obj "type" [("__name__", .str c)]
def Kook.v (k : Kook) : V := .obj "Cookie" [("version", k.version), ("name", k.name), ("value", k.value), ("port", k.port), ("port_specified", k.portSpec), ("domain", k.domain), ("domain_specified", k.domainSpec), ("domain_initial_dot", k.domainDot),
  ("path", k.path), ("path_specified", k.pathSpec), ("secure", k.secure), ("expires", k.expires), ("discard", k.discard), ("comment", k.comment), ("comment_url", k.commentUrl), ("_rest", k.rest), ("rfc2109", k.rfc), ("__class__", typeV k.cls)]
/-- The cookies by domain, path and name, in the order in which they were set first -/
abbrev Jar := List (T × List (T × List (T × Kook)))
def dictV {α : Type} (f : α → V) (l : List (T × α)) : V := .dct (l.map fun p => (.str p.1, f p.2))
def Jar.v (j : Jar) : V := dictV (dictV (dictV Kook.v)) j
/-- All cookies, each with its domain and path -/
def Jar.all (j : Jar) : List (T × T × Kook) := j.flatMap fun d => d.2.flatMap fun p => p.2.map fun c => (d.1, p.1, c.2)
theorem holds_app {l m : List (V × V)} {o p : List V} (h1 : Holds l o) (h2 : Holds m p) : Holds (l ++ m) (o ++ p) := by
  induction h1 with
  | nil => exact h2
  | leaf h _ ih => exact .leaf h ih
  | node h _ _ ih => rw [List.append_assoc]; exact .node h ih
theorem jar_holds (j : Jar) : ∃ l, j.v = .dct l ∧ Holds l (j.all.map (·.2.2.v)) := by
  refine ⟨_, rfl, ?_⟩
  have h1 : ∀ l : List (T × Kook), Holds (l.map fun p => (.str p.1, p.2.v)) (l.map (·.2.v)) := by
    intro l; induction l with | nil => exact .nil | cons a l ih => exact .leaf rfl ih
  have h2 : ∀ (d : T) (l : List (T × List (T × Kook))), Holds (l.map fun p => (.str p.1, dictV Kook.v p.2)) ((l.flatMap fun p => p.2.map fun c => (d, p.1, c.2)).map (·.2.2.v)) := by
    intro d l; induction l with
    | nil => exact .nil
    | cons a l ih => rw [List.flatMap_cons, List.map_append, List.map_map]; exact .node (h1 a.2) ih
  show Holds (j.map _) _
  unfold Jar.all
  induction j with
  | nil => exact .nil
  | cons a l ih => rw [List.flatMap_cons, List.map_append]; exact .node (h2 a.1 a.2) ih

/-! ### Loops over the jar -/

structure Js where
  todo : List V
  out : List T
section
/-- `iter(self)` is the body of `__iter__`, whose generator is that of `deepvalues`; `rp` and `st` are `repr(cookie)` and `str(cookie)`. -/
def jarItems (n k : Nat) (j : V) : Except V V := (jarIter { vW (fun m a => match m, a with | "deepvalues(_)", [v] => some (fun s => (deepV n k v, s)) | _, _ => none) cmps with } j ()).1
def jsT (n k : Nat) (rp st : V → Except V V) (m : String) (a : List V) : Option (M Js V V) := match m, a with
  | "[]", [] => some fun s => (.ok (.name "r"), { s with out := [] })
  | "iter(_)", [j] => some fun s => match jarItems n k j with | .ok (.lst l) => (.ok (.name "it"), { s with todo := l }) | .ok _ => unmodelled s | .error e => (.error e, s)
  | "repr(_)", [v] => some fun s => (rp v, s)
  | "str(_)", [v] => some fun s => (st v, s)
  | "_ + _", [.int a, .int b] => some (pure (.int (a + b)))
  | "_.append(_)", [.name "r", .str t] => some fun s => (.ok .none, { s with out := s.out ++ [t] })
  | "', '.join(_)", [.name "r"] => some fun s => (.ok (.str (joinT (cs ", ") s.out)), s)
  | "'<%s[%s]>' % (_, _)", [.str a, .str b] => some (pure (.str (60 :: a ++ 91 :: b ++ [93, 62])))
  | _, _ => none
def Wjs (n k : Nat) (rp st : V → Except V V) : World Js V := { vW (jsT n k rp st) cmps with next := fun _ s => match s.todo with | x :: r => (.ok (some x), { s with todo := r }) | [] => (.ok none, s) }
end
def jarV (c : T) (j : Jar) : V := .obj "CookieJar" [("_cookies", j.v), ("__class__", typeV c)]
theorem iter_v (c : T) (j : Jar) : ∃ N, ∀ k n, N ≤ k → N ≤ n → jarItems n k (jarV c j) = .ok (.lst (j.all.map (·.2.2.v))) := by
  obtain ⟨l, h1, h2⟩ := jar_holds j
  obtain ⟨N, h3⟩ := deep_v l _ h2
  refine ⟨N, fun k n hk hn => ?_⟩
  rw [← h3 k n hk hn, ← h1]; unfold jarItems jarIter; rfl
theorem len_v (c : T) (j : Jar) (rp st : V → Except V V) : ∃ N, ∀ k n, N ≤ k → N ≤ n → ∀ s, ∃ s', jarLen (Wjs n k rp st) n (jarV c j) s = (.ok (.int j.all.length), s') := by
  obtain ⟨N, h⟩ := iter_v c j
  refine ⟨N + j.all.length + 1, fun k n hk hn s => ?_⟩
  unfold jarLen
  simp only [bind_run, joined]
  generalize hR : overE (Wjs n k rp st) n _ _ _ _ _ = R
  have key : R.1 = .ok (.int j.all.length) := by
    rw [← hR]
    refine for_rel (G := List T) (Wjs n k rp st) (jarV c j) (.name "it") s (fun l g => ⟨l, g⟩) (j.all.map (·.2.2.v)) s.out ?_ (fun _ _ _ => rfl) (fun _ => rfl) _ _
      (fun l (b : V) _ => ∃ i : Int, b = .int i ∧ i + l.length = j.all.length) (fun (r : Except V V) _ => r = .ok (.int j.all.length)) ?_ ?_ n (by simp; omega) (.int 0) ⟨0, rfl, by simp⟩
    · show (match jarItems n k (jarV c j) with | .ok (.lst l) => _ | .ok _ => _ | .error e => _) = _; rw [h k n (by omega) (by omega)]
    · rintro _ g x r ⟨i, rfl, h1⟩
      exact ⟨g, rfl, i + 1, rfl, by simp at h1; omega⟩
    · rintro _ g ⟨i, rfl, h1⟩
      simp at h1; rw [h1]
  rcases R with ⟨r, s'⟩
  dsimp only at key; subst key
  exact ⟨s', rfl⟩
/-- The text of a jar, for any texts of its cookies: `repr()` in the one, `str()` in the other -/
theorem text_v (c : T) (j : Jar) (rp st : V → Except V V) (f g : Kook → T) (hf : ∀ x ∈ j.all, rp x.2.2.v = .ok (.str (f x.2.2))) (hg : ∀ x ∈ j.all, st x.2.2.v = .ok (.str (g x.2.2))) :
    ∃ N, ∀ k n, N ≤ k → N ≤ n → ∀ s, (∃ s', jarRepr (Wjs n k rp st) n (jarV c j) s = (.ok (.str (60 :: c ++ 91 :: joinT (cs ", ") (j.all.map fun x => f x.2.2) ++ [93, 62])), s')) ∧
      ∃ s', jarStr (Wjs n k rp st) n (jarV c j) s = (.ok (.str (60 :: c ++ 91 :: joinT (cs ", ") (j.all.map fun x => g x.2.2) ++ [93, 62])), s') := by
  obtain ⟨N, h⟩ := iter_v c j
  refine ⟨N + j.all.length + 1, fun k n hk hn s => ?_⟩
  have a1 : ∀ s, (Wjs n k rp st).call "[]" [] s = (.ok (.name "r"), { s with out := [] }) := fun _ => rfl
  have a2 : ∀ v s, (Wjs n k rp st).call "repr(_)" [v] s = (rp v, s) := fun _ _ => rfl
  have a3 : ∀ v s, (Wjs n k rp st).call "str(_)" [v] s = (st v, s) := fun _ _ => rfl
  have a4 : ∀ t s, (Wjs n k rp st).call "_.append(_)" [.name "r", .str t] s = (.ok .none, { s with out := s.out ++ [t] }) := fun _ _ => rfl
  have a5 : ∀ s, (Wjs n k rp st).attr "__class__" (jarV c j) s = (.ok (typeV c), s) := fun _ => rfl
  have a6 : ∀ s, (Wjs n k rp st).attr "__name__" (typeV c) s = (.ok (.str c), s) := fun _ => rfl
  have a7 : ∀ s, (Wjs n k rp st).call "', '.join(_)" [.name "r"] s = (.ok (.str (joinT (cs ", ") s.out)), s) := fun _ => rfl
  have a8 : ∀ a b s, (Wjs n k rp st).call "'<%s[%s]>' % (_, _)" [.str a, .str b] s = (.ok (.str (60 :: a ++ 91 :: b ++ [93, 62])), s) := fun _ _ _ => rfl
  have loop : ∀ (step : V → M Js V V) (f : Kook → T) (s0 : Js), (∀ x ∈ j.all, ∀ s, step x.2.2.v s = (.ok (.str (f x.2.2)), s)) →
      ∃ s', overE (Wjs n k rp st) n (jarV c j) () (fun (st' : Unit) i2 => do let x8 ← step i2; do_ (Wjs n k rp st) "_.append(_)" [.name "r", x8]; return (.inl ())) (fun st' => st') { s0 with out := [] } = (.ok (), s') ∧ s'.out = j.all.map fun x => f x.2.2 := by
    intro step f s0 hs
    generalize hR : overE (Wjs n k rp st) n _ _ _ _ _ = R
    have key : R.1 = .ok () ∧ R.2.out = j.all.map fun x => f x.2.2 := by
      rw [← hR]
      refine for_rel (G := List T) (Wjs n k rp st) (jarV c j) (.name "it") { s0 with out := [] } (fun l g => ⟨l, g⟩) (j.all.map (·.2.2.v)) [] ?_ (fun _ _ _ => rfl) (fun _ => rfl) _ _
        (fun l _ g => ∃ ys zs, l = ys.map (·.2.2.v) ∧ g = zs.map (fun x => f x.2.2) ∧ zs ++ ys = j.all) (fun r s => r = .ok () ∧ s.out = j.all.map fun x => f x.2.2) ?_ ?_ n (by simp; omega) () ⟨j.all, [], rfl, rfl, rfl⟩
      · show (match jarItems n k (jarV c j) with | .ok (.lst l) => _ | .ok _ => _ | .error e => _) = _; rw [h k n (by omega) (by omega)]
      · rintro _ g x r ⟨ys, zs, h1, rfl, h3⟩
        cases ys with
        | nil => cases h1
        | cons y ys =>
          injection h1 with h1 h2; subst h1 h2
          simp only [bind_run, hs y (by rw [← h3]; simp), a4, do_, pure_run]
          exact ⟨_, rfl, ys, zs ++ [y], rfl, by simp, by simp [← h3]⟩
      · rintro _ g ⟨ys, zs, h1, rfl, h3⟩
        cases ys with
        | cons _ _ => cases h1
        | nil => exact ⟨rfl, by rw [← h3]; simp⟩
    exact ⟨R.2, Prod.ext key.1 rfl, key.2⟩
  constructor
  · obtain ⟨s', h1, h2⟩ := loop (fun v => (Wjs n k rp st).call "repr(_)" [v]) f s fun x hx s => by rw [a2, hf x hx]
    refine ⟨s', ?_⟩
    unfold jarRepr
    simp only [bind_run, a1, joined]
    rw [h1]; simp only [a5, a6, a7, a8, h2, pure_run]
  · obtain ⟨s', h1, h2⟩ := loop (fun v => (Wjs n k rp st).call "str(_)" [v]) g s fun x hx s => by rw [a3, hg x hx]
    refine ⟨s', ?_⟩
    unfold jarStr
    simp only [bind_run, a1, joined]
    rw [h1]; simp only [a5, a6, a7, a8, h2, pure_run]
end PyLean.CoreLibs.ValMod.Ja
