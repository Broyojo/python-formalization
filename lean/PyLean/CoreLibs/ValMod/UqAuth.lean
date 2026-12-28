import PyLean.CoreLibs.ValMod.WebLaws

/-! # Password managers of `Lib/urllib/request.py` on actual realms, URIs and stores

The state is the actual store. `Web.reducedS d u` is the reduced form of the URI `u`, with the default
port put in if `d`, as the entry values-urlrequest-passwords fixes it for `_reduce_uri_with_scheme`;
`Web.refused` is the ValueError of `urlsplit` for a wrong host. -/

namespace PyLean.CoreLibs.ValMod.Uq

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open Web (reducedS Red)

/-! ## Dicts: pairs in the order of the keys -/

section
variable {K A : Type} [DecidableEq K]
def dget (d : List (K × A)) (k : K) : Option A := match d with | [] => none | p :: r => if p.1 = k then some p.2 else dget r k
def dset (d : List (K × A)) (k : K) (a : A) : List (K × A) := match d with | [] => [(k, a)] | p :: r => if p.1 = k then (k, a) :: r else p :: dset r k a
theorem dget_dset (d : List (K × A)) (k k' : K) (a : A) : dget (dset d k a) k' = if k = k' then some a else dget d k' := by
  induction d with
  | nil => simp [dset, dget]
  | cons p d ih =>
    by_cases h : p.1 = k
    · subst h; by_cases h2 : p.1 = k' <;> simp [dset, dget, h2]
    · by_cases h2 : p.1 = k'
      · have : ¬k = k' := fun e => h (h2.trans e.symm)
        subst h2; simp [dset, dget, h, this]
      · simp [dset, dget, h, h2, ih]
theorem keys_dset (d : List (K × A)) (k : K) (a : A) : (dset d k a).map Prod.fst = if k ∈ d.map Prod.fst then d.map Prod.fst else d.map Prod.fst ++ [k] := by
  induction d with
  | nil => simp [dset]
  | cons p d ih =>
    by_cases h : p.1 = k
    · subst h; simp [dset]
    · have h' : ¬k = p.1 := fun e => h e.symm
      by_cases h2 : k ∈ d.map Prod.fst
      · rw [if_pos h2] at ih; rw [if_pos (by simp only [List.map_cons, List.mem_cons]; exact .inr h2)]
        simp only [dset, h, if_false, List.map_cons, ih]
      · rw [if_neg h2] at ih; rw [if_neg (by simp only [List.map_cons, List.mem_cons, h', false_or]; exact h2)]
        simp only [dset, h, if_false, List.map_cons, ih, List.cons_append]
/-- What setting the keys `ks`, one after the other, to `a` makes of `d`: these keys have `a` and the
others what they had; the old keys are first and in their order, then the new ones in that of `ks`. -/
def SetAll (d : List (K × A)) (ks : List K) (a : A) (d' : List (K × A)) : Prop :=
  (∀ k, dget d' k = if k ∈ ks then some a else dget d k) ∧
  ∃ new, d'.map Prod.fst = d.map Prod.fst ++ new ∧ new.Sublist ks ∧ new.Nodup ∧ ∀ k, k ∈ new ↔ k ∈ ks ∧ k ∉ d.map Prod.fst
/-- The new keys come as they come first in `ks`: for `ks` cut anywhere this holds of its first part. -/
theorem setAll_foldl (a : A) : ∀ (ks : List K) (d : List (K × A)), SetAll d ks a (ks.foldl (fun d k => dset d k a) d)
  | [], d => ⟨fun k => by simp, [], by simp, by simp, by simp, by simp⟩
  | k :: ks, d => by
    obtain ⟨h1, new, h2, h3, h4, h5⟩ := setAll_foldl a ks (dset d k a)
    refine ⟨fun k' => ?_, ?_⟩
    · rw [List.foldl_cons, h1, dget_dset]
      by_cases e : k' = k
      · subst e; simp
      · simp [e, Ne.symm e]
    · rw [List.foldl_cons, h2, keys_dset]
      by_cases hk : k ∈ d.map Prod.fst
      · rw [if_pos hk]
        refine ⟨new, rfl, h3.cons _, h4, fun k' => ?_⟩
        rw [h5, keys_dset, if_pos hk]
        by_cases e : k' = k
        · subst e; simp only [hk, not_true, and_false]
        · simp only [List.mem_cons, e, false_or]
      · rw [if_neg hk]
        have hn : k ∉ new := fun h => by have := ((h5 k).1 h).2; rw [keys_dset, if_neg hk] at this; simp at this
        refine ⟨k :: new, by simp, h3.cons_cons k, List.nodup_cons.2 ⟨hn, h4⟩, fun k' => ?_⟩
        rw [List.mem_cons, h5, keys_dset, if_neg hk]
        by_cases e : k' = k
        · subst e; simp only [true_or, List.mem_cons, true_and, true_iff]; exact hk
        · simp only [List.mem_cons, e, false_or, List.mem_append, List.not_mem_nil, or_false]
end

/-! ## The bodies -/

/-- A reduced URI: the scheme or None, the authority and the path -/
abbrev Key := Option T × Red
/-- `_reduce_uri_with_scheme(u, d)` -/
def red (nf : T → T) (ip : T → Option Bool) (d : Bool) (u : T) : Except V Key :=
  match refused nf ip u with | some e => .error (excOf e) | none => .ok (reducedS d u)
/-- `_is_suburi_with_scheme(base, test)` -/
def subUri (base test : Key) : Bool := Web.agreeB base.1 test.1 && Web.underB base.2 test.2

/-- `passwd`: for each realm the URIs, a tuple of reduced ones, with the user and the password `A` -/
abbrev Store (A : Type) := List (Option T × List (List Key × A))
variable {A : Type} (nf : T → T) (ip : T → Option Bool)

/-- `uri` is the list of the URIs; one text is a list of one. -/
def addPassword (st : Store A) (realm : Option T) (uri : List T) (a : A) : Store A × Except V Unit :=
  let st := if (dget st realm).isNone then dset st realm [] else st
  go st [true, false]
where
  go (st : Store A) : List Bool → Store A × Except V Unit
    | [] => (st, .ok ())
    | d :: ds => match uri.mapM (red nf ip d) with
      | .error e => (st, .error e)
      | .ok k => go (dset st realm (dset ((dget st realm).getD []) k a)) ds

def findUser (st : Store A) (realm : Option T) (authuri : T) : Except V (Option A) :=
  let domains := (dget st realm).getD []
  go domains [true, false]
where
  go (domains : List (List Key × A)) : List Bool → Except V (Option A)
    | [] => .ok none
    | d :: ds => do
      let r ← red nf ip d authuri
      match domains.find? fun p => p.1.any fun uri => subUri uri r with
      | some p => return some p.2
      | none => go domains ds

/-- `HTTPPasswordMgrWithDefaultRealm.find_user_password`; the user is None if the first of `A` is. -/
def findDefault (st : Store (Option T × A)) (realm : Option T) (authuri : T) : Except V (Option (Option T × A)) := do
  let r ← findUser nf ip st realm authuri
  match r with
  | some (some u, pw) => return some (some u, pw)
  | _ => findUser nf ip st none authuri

def updateAuth (auth : List (Key × A)) (uri : List T) (is : A) : List (Key × A) × Except V Unit :=
  go auth ([true, false].flatMap fun d => uri.map fun u => (d, u))
where
  go (auth : List (Key × A)) : List (Bool × T) → List (Key × A) × Except V Unit
    | [] => (auth, .ok ())
    | (d, u) :: r => match red nf ip d u with
      | .error e => (auth, .error e)
      | .ok k => go (dset auth k is) r

def isAuth (auth : List (Key × A)) (authuri : T) : Except V (Option A) := go [true, false]
where
  go : List Bool → Except V (Option A)
    | [] => .ok none
    | d :: ds => do
      let r ← red nf ip d authuri
      match auth.find? fun p => subUri p.1 r with
      | some p => return some p.2
      | none => go ds

/-! ## The specifications -/

/-- `test` is at `base` or below it: the schemes agree or one is None, the authorities are the same, and
the path is the same or goes on after a slash. -/
def Covers (base test : Key) : Prop := Web.Agree base.1 test.1 ∧ base.2.1 = test.2.1 ∧ Web.Under base.2.2 test.2.2
theorem covers_iff (b t : Key) : subUri b t = true ↔ Covers b t := by
  unfold subUri Covers; rw [Bool.and_eq_true, Web.underB_iff, Web.agree_iff]

/-- `a` belongs to the first key of `d` with `P`. -/
def FirstOf {K : Type} (d : List (K × A)) (P : K → Prop) (a : A) : Prop := ∃ pre k post, d = pre ++ (k, a) :: post ∧ P k ∧ ∀ q ∈ pre, ¬P q.1
/-- The answer for a URI: the first entry that covers it with the default port put in; if there is
none, the first that covers it as it is written; else nothing. -/
def Answer {K : Type} (d : List (K × A)) (P : Key → K → Prop) (u : T) : Option A → Prop
  | some a => FirstOf d (P (reducedS true u)) a ∨ ((∀ q ∈ d, ¬P (reducedS true u) q.1) ∧ FirstOf d (P (reducedS false u)) a)
  | none => ∀ q ∈ d, ¬P (reducedS true u) q.1 ∧ ¬P (reducedS false u) q.1
/-- One of the URIs of an entry covers the tested one. -/
def AnyCovers (test : Key) (uris : List Key) : Prop := ∃ b ∈ uris, Covers b test

/-- **`add_password(realm, uri, user, passwd)`** without a wrong URI: the two tuples of the reduced
URIs, first with the default ports and then without, have the pair in the dict of the realm; nothing
else changes, and a new key comes after the old ones. With a wrong URI: the ValueError of the first
one, and no password is changed. -/
def AddSpec (F : (T → T) → (T → Option Bool) → Store A → Option T → List T → A → Store A × Except V Unit) : Prop :=
  ∀ nf ip st realm uri a,
    ((∀ u ∈ uri, refused nf ip u = none) →
      (F nf ip st realm uri a).2 = .ok () ∧
      (∀ r, r ≠ realm → dget (F nf ip st realm uri a).1 r = dget st r) ∧
      ∃ d, dget (F nf ip st realm uri a).1 realm = some d ∧
        SetAll ((dget st realm).getD []) [uri.map (reducedS true), uri.map (reducedS false)] a d) ∧
    (∀ pre u post e, uri = pre ++ u :: post → (∀ x ∈ pre, refused nf ip x = none) → refused nf ip u = some e →
      (F nf ip st realm uri a).2 = .error (excOf e) ∧
      ∀ r, (dget (F nf ip st realm uri a).1 r).getD [] = (dget st r).getD [])

/-- **`find_user_password(realm, authuri)`**: `Answer` in the dict of the realm (a realm that is not
there has none); the ValueError of a wrong URI, whatever is in the store. -/
def FindSpec (F : (T → T) → (T → Option Bool) → Store A → Option T → T → Except V (Option A)) : Prop :=
  ∀ nf ip st realm u, (∀ e, refused nf ip u = some e → F nf ip st realm u = .error (excOf e)) ∧
    (refused nf ip u = none → ∃ r, F nf ip st realm u = .ok r ∧ Answer ((dget st realm).getD []) AnyCovers u r)

/-- **With the default realm**: the answer in the realm if it has a user, else that of the realm None. -/
def DefaultSpec (F : (T → T) → (T → Option Bool) → Store (Option T × A) → Option T → T → Except V (Option (Option T × A))) : Prop :=
  ∀ nf ip st realm u, (∀ e, refused nf ip u = some e → F nf ip st realm u = .error (excOf e)) ∧
    (refused nf ip u = none → ∃ r, F nf ip st realm u = .ok r ∧
      ((∃ user pw, r = some (some user, pw) ∧ Answer ((dget st realm).getD []) AnyCovers u r) ∨
       (∃ r', Answer ((dget st realm).getD []) AnyCovers u r' ∧ (∀ user pw, r' ≠ some (some user, pw)) ∧
          Answer ((dget st none).getD []) AnyCovers u r)))

/-- **`update_authenticated(uri, is_authenticated)`**: each reduced URI, first all with the default
ports and then all without, has the value; at a wrong URI its ValueError, and the ones before it are set. -/
def UpdateSpec (F : (T → T) → (T → Option Bool) → List (Key × A) → List T → A → List (Key × A) × Except V Unit) : Prop :=
  ∀ nf ip auth uri a,
    ((∀ u ∈ uri, refused nf ip u = none) → (F nf ip auth uri a).2 = .ok () ∧
      SetAll auth (uri.map (reducedS true) ++ uri.map (reducedS false)) a (F nf ip auth uri a).1) ∧
    (∀ pre u post e, uri = pre ++ u :: post → (∀ x ∈ pre, refused nf ip x = none) → refused nf ip u = some e →
      (F nf ip auth uri a).2 = .error (excOf e) ∧ SetAll auth (pre.map (reducedS true)) a (F nf ip auth uri a).1)

/-- **`is_authenticated(authuri)`**: `Answer` in the dict of the reduced URIs, None if none covers it. -/
def IsAuthSpec (F : (T → T) → (T → Option Bool) → List (Key × A) → T → Except V (Option A)) : Prop :=
  ∀ nf ip auth u, (∀ e, refused nf ip u = some e → F nf ip auth u = .error (excOf e)) ∧
    (refused nf ip u = none → ∃ r, F nf ip auth u = .ok r ∧ Answer auth (fun t b => Covers b t) u r)

/-! ## The proofs -/

theorem red_ok {nf ip} {u : T} (d : Bool) (h : refused nf ip u = none) : red nf ip d u = .ok (reducedS d u) := by unfold red; rw [h]
theorem red_bad {nf ip} {u : T} {e} (d : Bool) (h : refused nf ip u = some e) : red nf ip d u = .error (excOf e) := by unfold red; rw [h]
theorem mapM_ok {nf ip} (d : Bool) : ∀ (l : List T), (∀ u ∈ l, refused nf ip u = none) → l.mapM (red nf ip d) = .ok (l.map (reducedS d))
  | [], _ => rfl
  | u :: l, h => by
    rw [List.mapM_cons, red_ok d (h u (by simp)), mapM_ok d l fun x hx => h x (by simp [hx])]; rfl
theorem mapM_bad {nf ip} (d : Bool) {u : T} {e} (post : List T) (hu : refused nf ip u = some e) : ∀ (pre : List T), (∀ x ∈ pre, refused nf ip x = none) →
    (pre ++ u :: post).mapM (red nf ip d) = .error (excOf e)
  | [], _ => by rw [List.nil_append, List.mapM_cons, red_bad d hu]; rfl
  | x :: pre, h => by
    rw [List.cons_append, List.mapM_cons, red_ok d (h x (by simp)), mapM_bad d post hu pre fun y hy => h y (by simp [hy])]; rfl

theorem add_spec : AddSpec (A := A) addPassword := by
  intro nf ip st realm uri a
  have h0 : ∀ r, (dget (if (dget st realm).isNone then dset st realm [] else st) r).getD [] = (dget st r).getD [] := by
    intro r
    cases h : dget st realm with
    | some d => simp
    | none =>
      simp only [Option.isNone_none, if_true, dget_dset]
      by_cases e : realm = r
      · subst e; simp [h]
      · simp [e]
  have h0' : ∀ r, r ≠ realm → dget (if (dget st realm).isNone then dset st realm [] else st) r = dget st r := by
    intro r hr
    split
    · rw [dget_dset, if_neg (Ne.symm hr)]
    · rfl
  refine ⟨fun h => ?_, fun pre u post e hu h1 h2 => ?_⟩
  · have := mapM_ok (nf := nf) (ip := ip) true uri h
    have h2 := mapM_ok (nf := nf) (ip := ip) false uri h
    unfold addPassword
    simp only [addPassword.go, this, h2]
    refine ⟨trivial, fun r hr => ?_, _, by rw [dget_dset, if_pos rfl], ?_⟩
    · rw [dget_dset, if_neg (Ne.symm hr), dget_dset, if_neg (Ne.symm hr)]; exact h0' r hr
    · rw [dget_dset, if_pos rfl, h0]
      exact setAll_foldl a [uri.map (reducedS true), uri.map (reducedS false)] _
  · subst hu
    unfold addPassword
    simp only [addPassword.go, mapM_bad true post h2 pre h1]
    exact ⟨trivial, h0⟩

theorem first_of_find {K : Type} (d : List (K × A)) (f : K → Bool) (P : K → Prop) (hf : ∀ k, f k = true ↔ P k) :
    (∀ p, d.find? (fun p => f p.1) = some p → FirstOf d P p.2) ∧ (d.find? (fun p => f p.1) = none → ∀ q ∈ d, ¬P q.1) := by
  refine ⟨fun p h => ?_, fun h q hq hp => ?_⟩
  · obtain ⟨h1, pre, post, h2, h3⟩ := List.find?_eq_some_iff_append.1 h
    exact ⟨pre, p.1, post, h2, (hf _).1 h1, fun q hq hp => by have := h3 q hq; rw [(hf _).2 hp] at this; cases this⟩
  · have := List.find?_eq_none.1 h q hq; exact this ((hf _).2 hp)

theorem find_go {K : Type} (d : List (K × A)) (f : Key → K → Bool) (P : Key → K → Prop) (hf : ∀ t k, f t k = true ↔ P t k) (u : T) :
    Answer d P u (match d.find? (fun p => f (reducedS true u) p.1) with
      | some p => some p.2
      | none => (d.find? (fun p => f (reducedS false u) p.1)).map (·.2)) := by
  have h1 := first_of_find d (f (reducedS true u)) (P (reducedS true u)) (hf _)
  have h2 := first_of_find d (f (reducedS false u)) (P (reducedS false u)) (hf _)
  cases h3 : d.find? (fun p => f (reducedS true u) p.1) with
  | some p => exact .inl (h1.1 p h3)
  | none =>
    cases h4 : d.find? (fun p => f (reducedS false u) p.1) with
    | some p => exact .inr ⟨h1.2 h3, h2.1 p h4⟩
    | none => exact fun q hq => ⟨h1.2 h3 q hq, h2.2 h4 q hq⟩

theorem any_iff (t : Key) (l : List Key) : (l.any fun uri => subUri uri t) = true ↔ AnyCovers t l := by
  rw [List.any_eq_true]; unfold AnyCovers; simp only [covers_iff]

theorem findUser_spec : FindSpec (A := A) findUser := by
  intro nf ip st realm u
  refine ⟨fun e h => ?_, fun h => ⟨_, ?_, find_go _ (fun t l => l.any fun uri => subUri uri t) AnyCovers any_iff u⟩⟩
  · unfold findUser; simp only [findUser.go, red_bad true h]; rfl
  · unfold findUser; simp only [findUser.go, red_ok _ h, bind, Except.bind, pure, Except.pure]
    cases ((dget st realm).getD []).find? (fun p => p.1.any fun uri => subUri uri (reducedS true u)) <;>
      cases ((dget st realm).getD []).find? (fun p => p.1.any fun uri => subUri uri (reducedS false u)) <;> rfl

theorem default_spec : DefaultSpec (A := A) findDefault := by
  intro nf ip st realm u
  refine ⟨fun e h => ?_, fun h => ?_⟩
  · unfold findDefault; rw [(findUser_spec nf ip st realm u).1 e h]; rfl
  · obtain ⟨r1, h1, h2⟩ := (findUser_spec nf ip st realm u).2 h
    obtain ⟨r2, h3, h4⟩ := (findUser_spec nf ip st none u).2 h
    unfold findDefault; rw [h1, h3]
    match r1, h2 with
    | some (some user, pw), h2 => exact ⟨_, rfl, .inl ⟨user, pw, rfl, h2⟩⟩
    | some (none, pw), h2 => exact ⟨_, rfl, .inr ⟨_, h2, by simp, h4⟩⟩
    | none, h2 => exact ⟨_, rfl, .inr ⟨_, h2, by simp, h4⟩⟩

theorem updGo (a : A) : ∀ (l r : List (Bool × T)) (auth : List (Key × A)), (∀ p ∈ l, refused nf ip p.2 = none) →
    updateAuth.go nf ip a auth (l ++ r) = updateAuth.go nf ip a ((l.map fun p => reducedS p.1 p.2).foldl (fun d k => dset d k a) auth) r
  | [], _, _, _ => rfl
  | (d, u) :: l, r, auth, h => by
    rw [List.cons_append, updateAuth.go, red_ok d (h (d, u) (by simp))]
    exact updGo a l r _ fun p hp => h p (by simp [hp])

theorem update_spec : UpdateSpec (A := A) updateAuth := by
  intro nf ip auth uri a
  refine ⟨fun h => ?_, fun pre u post e hu h1 h2 => ?_⟩
  · have := updGo nf ip a ([true, false].flatMap fun d => uri.map fun u => (d, u)) [] auth (by
      intro p hp; simp at hp; rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> exact h x hx)
    rw [List.append_nil] at this
    unfold updateAuth; rw [this, updateAuth.go]
    refine ⟨rfl, ?_⟩
    have e : ([true, false].flatMap fun d => uri.map fun u => (d, u)).map (fun p => reducedS p.1 p.2) = uri.map (reducedS true) ++ uri.map (reducedS false) := by
      simp [Function.comp_def]
    rw [e]; exact setAll_foldl a _ _
  · subst hu
    have := updGo nf ip a (pre.map fun u => (true, u)) ((true, u) :: (post.map fun u => (true, u)) ++ (pre ++ u :: post).map fun u => (false, u)) auth (by
      intro p hp; simp at hp; obtain ⟨x, hx, rfl⟩ := hp; exact h1 x hx)
    have e : ([true, false].flatMap fun d => (pre ++ u :: post).map fun u => (d, u)) = (pre.map fun u => (true, u)) ++ ((true, u) :: (post.map fun u => (true, u)) ++ (pre ++ u :: post).map fun u => (false, u)) := by simp
    unfold updateAuth; rw [e, this, List.cons_append, updateAuth.go, red_bad true h2]
    refine ⟨rfl, ?_⟩
    have e2 : (pre.map fun u => (true, u)).map (fun p => reducedS p.1 p.2) = pre.map (reducedS true) := by simp [Function.comp_def]
    rw [e2]; exact setAll_foldl a _ _

theorem isAuth_spec : IsAuthSpec (A := A) isAuth := by
  intro nf ip auth u
  refine ⟨fun e h => ?_, fun h => ⟨_, ?_, find_go _ (fun t b => subUri b t) (fun t b => Covers b t) (fun t b => covers_iff b t) u⟩⟩
  · unfold isAuth; simp only [isAuth.go, red_bad true h]; rfl
  · unfold isAuth; simp only [isAuth.go, red_ok _ h, bind, Except.bind, pure, Except.pure]
    cases auth.find? (fun p => subUri p.1 (reducedS true u)) <;>
      cases auth.find? (fun p => subUri p.1 (reducedS false u)) <;> rfl

end PyLean.CoreLibs.ValMod.Uq
