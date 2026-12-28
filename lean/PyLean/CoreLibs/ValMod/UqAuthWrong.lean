import PyLean.CoreLibs.ValMod.UqAuth

/-! # Wrong bodies for `UqAuth.lean`, each refuted on actual URIs and stores; the closed statements

The password or the value is a number here. -/

namespace PyLean.CoreLibs.ValMod.Uq.Wrong

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Uq
open Web (reducedS)

def ip0 (_ : T) : Option Bool := none
theorem ok0 {u : T} (h : (refused id ip0 u).isNone = true) : refused id ip0 u = none := by cases h1 : refused id ip0 u <;> simp_all
def get2 (r : Except V (Option Nat)) : Option (Option Nat) := r.toOption

/-! `find_user_password` and `is_authenticated`: a function that answers another than the body for one store -/

theorem answer_one {K : Type} {d : List (K × Nat)} {P : Key → K → Prop} {u : T} {r r' : Option Nat} (h : Answer d P u r) (h' : Answer d P u r') : r = r' := by
  have one : ∀ {Q : K → Prop} {a b : Nat}, FirstOf d Q a → FirstOf d Q b → a = b := by
    rintro Q a b ⟨p, k, q, h1, h2, h3⟩ ⟨p', k', q', h1', h2', h3'⟩
    rw [h1] at h1'
    rcases List.append_eq_append_iff.1 h1' with ⟨x, e1, e2⟩ | ⟨x, e1, e2⟩
    · cases x with
      | nil => simp at e2; exact e2.1.2
      | cons y x => simp at e2; exact absurd h2 (by have := h3' y (by rw [e1]; simp); rw [← e2.1] at this; exact this)
    · cases x with
      | nil => simp at e2; exact e2.1.2.symm
      | cons y x => simp at e2; exact absurd h2' (by have := h3 y (by rw [e1]; simp); rw [← e2.1] at this; exact this)
  have no : ∀ {Q : K → Prop} {a : Nat}, FirstOf d Q a → ¬∀ q ∈ d, ¬Q q.1 := by
    rintro Q a ⟨p, k, q, h1, h2, _⟩ h; exact h (k, a) (by rw [h1]; simp) h2
  match r, r', h, h' with
  | none, none, _, _ => rfl
  | some a, none, h, h' => rcases h with h | ⟨_, h⟩
                           · exact absurd (fun q hq => (h' q hq).1) (no h)
                           · exact absurd (fun q hq => (h' q hq).2) (no h)
  | none, some a, h', h => rcases h with h | ⟨_, h⟩
                           · exact absurd (fun q hq => (h' q hq).1) (no h)
                           · exact absurd (fun q hq => (h' q hq).2) (no h)
  | some a, some b, h, h' => rcases h with h | ⟨h1, h⟩ <;> rcases h' with h' | ⟨h1', h'⟩
                             · rw [one h h']
                             · exact absurd h1' (no h)
                             · exact absurd h1 (no h')
                             · rw [one h h']

abbrev FiF := (T → T) → (T → Option Bool) → Store Nat → Option T → T → Except V (Option Nat)
theorem fi_no (F : FiF) (st : Store Nat) (realm : Option T) (u : T) (hu : (refused id ip0 u).isNone = true)
    (h : get2 (F id ip0 st realm u) ≠ get2 (findUser id ip0 st realm u)) : ¬FindSpec F := fun hF => by
  obtain ⟨r, h1, h2⟩ := (hF id ip0 st realm u).2 (ok0 hu)
  obtain ⟨r', h1', h2'⟩ := (findUser_spec id ip0 st realm u).2 (ok0 hu)
  rw [h1, h1', answer_one h2 h2'] at h; exact h rfl
/-- The URI only as it is written, without the default port. -/
def fiPlain : FiF := fun nf ip st realm u => (refused nf ip u).elim
  (.ok ((((dget st realm).getD []).find? fun p => p.1.any fun k => subUri k (reducedS false u)).map (·.2))) (fun e => .error (excOf e))
/-- The tested URI and that of the store in the other order: a password for `/a` is sent to `/`. -/
def fiSwap : FiF := fun nf ip st realm u => (refused nf ip u).elim
  (.ok ((((dget st realm).getD []).find? fun p => p.1.any fun k => subUri (reducedS true u) k).map (·.2))) (fun e => .error (excOf e))
/-- The last entry that covers the URI. -/
def fiLast : FiF := fun nf ip st realm u => findUser nf ip [(realm, ((dget st realm).getD []).reverse)] realm u
/-- Any realm. -/
def fiRealm : FiF := fun nf ip st _ u => findUser nf ip [(none, st.flatMap (·.2))] none u
def st1 (us : List (String × Nat)) : Store Nat := [(none, us.map fun p => ([(none, (cs p.1, [47]))], p.2))]
theorem not_fiPlain : ¬FindSpec fiPlain := fi_no _ (st1 [("h:80", 1)]) none (cs "http://h/") (by decide +kernel) (by decide +kernel)
theorem not_fiSwap : ¬FindSpec fiSwap := fi_no _ [(none, [([(none, (cs "h", cs "/a"))], 1)])] none (cs "//h/") (by decide +kernel) (by decide +kernel)
theorem not_fiLast : ¬FindSpec fiLast := fi_no _ (st1 [("h", 1), ("h", 2)]) none (cs "h") (by decide +kernel) (by decide +kernel)
theorem not_fiRealm : ¬FindSpec fiRealm := fi_no _ (st1 [("h", 1)]) (some []) (cs "h") (by decide +kernel) (by decide +kernel)

abbrev IaF := (T → T) → (T → Option Bool) → List (Key × Nat) → T → Except V (Option Nat)
theorem ia_no (F : IaF) (d : List (Key × Nat)) (u : T) (hu : (refused id ip0 u).isNone = true)
    (h : get2 (F id ip0 d u) ≠ get2 (isAuth id ip0 d u)) : ¬IsAuthSpec F := fun hF => by
  obtain ⟨r, h1, h2⟩ := (hF id ip0 d u).2 (ok0 hu)
  obtain ⟨r', h1', h2'⟩ := (isAuth_spec id ip0 d u).2 (ok0 hu)
  rw [h1, h1', answer_one h2 h2'] at h; exact h rfl
/-- Only the same URI, `authenticated.get(reduced)`. -/
def iaGet : IaF := fun nf ip d u => (refused nf ip u).elim (.ok ((dget d (reducedS true u)).or (dget d (reducedS false u)))) (fun e => .error (excOf e))
def iaPlain : IaF := fun nf ip d u => (refused nf ip u).elim (.ok ((d.find? fun p => subUri p.1 (reducedS false u)).map (·.2))) (fun e => .error (excOf e))
/-- The last one. -/
def iaLast : IaF := fun nf ip d u => isAuth nf ip d.reverse u
def au (us : List (String × String × Nat)) : List (Key × Nat) := us.map fun p => ((none, (cs p.1, cs p.2.1)), p.2.2)
theorem not_iaGet : ¬IsAuthSpec iaGet := ia_no _ (au [("h", "/", 1)]) (cs "//h/a") (by decide +kernel) (by decide +kernel)
theorem not_iaPlain : ¬IsAuthSpec iaPlain := ia_no _ (au [("h:80", "/", 1)]) (cs "http://h/") (by decide +kernel) (by decide +kernel)
theorem not_iaLast : ¬IsAuthSpec iaLast := ia_no _ (au [("h", "/", 1), ("h", "/a", 2)]) (cs "//h/a") (by decide +kernel) (by decide +kernel)

/-! The default realm -/
abbrev DeF := (T → T) → (T → Option Bool) → Store (Option T × Nat) → Option T → T → Except V (Option (Option T × Nat))
def pw (r : Except V (Option (Option T × Nat))) : Option Nat := (r.toOption.getD none).map (·.2)
/-- The realm None never. -/
def deNone : DeF := fun nf ip st realm u => findUser nf ip st realm u
/-- The realm None first. -/
def deFirst : DeF := fun nf ip st realm u => match findUser nf ip st none u with | .ok none => findUser nf ip st realm u | r => r
/-- The realm None only if the realm is not in the store. -/
def deHas : DeF := fun nf ip st realm u => findUser nf ip st (if (dget st realm).isSome then realm else none) u
def two (us vs : String) : Store (Option T × Nat) :=
  [(some [], [([(none, (cs us, [47]))], (some [], 1))]), (none, [([(none, (cs vs, [47]))], (some [], 2))])]
theorem de_none (st : Store (Option T × Nat)) (u : T) (hu : (refused id ip0 u).isNone = true) (n : Nat) (hn : ∀ r, Answer ((dget st none).getD []) AnyCovers u r → r.map (·.2) = some n)
    (h0 : ∀ q ∈ (dget st (some [])).getD [], ¬AnyCovers (reducedS true u) q.1 ∧ ¬AnyCovers (reducedS false u) q.1)
    (F : DeF) (h : pw (F id ip0 st (some []) u) ≠ some n) : ¬DefaultSpec F := fun hF => by
  obtain ⟨r, h1, ⟨a, b, rfl, h2⟩ | ⟨_, _, _, h2⟩⟩ := (hF id ip0 st (some []) u).2 (ok0 hu)
  · rcases h2 with ⟨x, k, y, e, h3, _⟩ | ⟨_, x, k, y, e, h3, _⟩
    · exact (h0 (k, (some a, b)) (by rw [e]; exact List.mem_append_right _ List.mem_cons_self)).1 h3
    · exact (h0 (k, (some a, b)) (by rw [e]; exact List.mem_append_right _ List.mem_cons_self)).2 h3
  · rw [h1] at h; exact h (hn r h2)
instance (t : Key) (l : List Key) : Decidable (AnyCovers t l) := decidable_of_iff _ (any_iff t l)
theorem two_none (r) (h : Answer ((dget (two "g" "h") none).getD []) AnyCovers (cs "h") r) : r.map (·.2) = some 2 := by
  match r, h with
  | none, h => exact absurd (h _ (List.mem_singleton.2 rfl)).1 (by decide +kernel)
  | some a, h =>
    have : ∀ {Q}, FirstOf ((dget (two "g" "h") none).getD []) Q a → a = (some [], 2) := by
      rintro Q ⟨x, k, y, e, _⟩
      have : (k, a) ∈ (dget (two "g" "h") none).getD [] := by rw [e]; simp
      have := List.mem_singleton.1 this; injection this
    rcases h with h | ⟨_, h⟩ <;> rw [this h] <;> rfl
theorem not_deNone : ¬DefaultSpec deNone := de_none (two "g" "h") (cs "h") (by decide +kernel) 2 two_none (by decide +kernel) _ (by decide +kernel)
theorem not_deHas : ¬DefaultSpec deHas := de_none (two "g" "h") (cs "h") (by decide +kernel) 2 two_none (by decide +kernel) _ (by decide +kernel)
theorem not_deFirst : ¬DefaultSpec deFirst := fun hF => by
  obtain ⟨r, h1, h2⟩ := (hF id ip0 (two "h" "h") (some []) (cs "h")).2 (ok0 (by decide +kernel))
  have e : r.map (·.2) = some 2 := by
    have h3 : (deFirst id ip0 (two "h" "h") (some []) (cs "h")).toOption = some r := by rw [h1]; rfl
    have h4 : pw (deFirst id ip0 (two "h" "h") (some []) (cs "h")) = some 2 := by decide +kernel
    unfold pw at h4; rw [h3] at h4; exact h4
  have h5 : ∀ {Q} {a : Option T × Nat}, FirstOf ((dget (two "h" "h") (some [])).getD []) Q a → a = (some [], 1) := by
    rintro Q a ⟨x, k, y, e, _⟩
    have : (k, a) ∈ (dget (two "h" "h") (some [])).getD [] := by rw [e]; simp
    have := List.mem_singleton.1 this; injection this
  have h6 : ∀ r', Answer ((dget (two "h" "h") (some [])).getD []) AnyCovers (cs "h") r' → r' = some (some [], 1) := by
    intro r' h
    match r', h with
    | none, h => exact absurd (h _ (List.mem_singleton.2 rfl)).1 (by decide +kernel)
    | some a, h => rcases h with h | ⟨_, h⟩ <;> rw [h5 h]
  rcases h2 with ⟨_, _, _, h2⟩ | ⟨r', h2, h3, _⟩
  · rw [h6 r h2] at e; exact absurd e (by decide)
  · exact h3 _ _ (h6 r' h2)

/-! `add_password` and `update_authenticated` -/
abbrev AdF := (T → T) → (T → Option Bool) → Store Nat → Option T → List T → Nat → Store Nat × Except V Unit
/-- Only with the default port. -/
def adOne : AdF := fun nf ip st realm uri a => match (addPassword nf ip st realm uri a).2 with
  | .ok _ => (dset st realm (dset ((dget st realm).getD []) (uri.map (reducedS true)) a), .ok ())
  | r => (st, r)
/-- The dict of the realm begins anew. -/
def adNew : AdF := fun nf ip st realm uri a => addPassword nf ip (dset st realm []) realm uri a
/-- Each URI is a key of its own. -/
def adEach : AdF := fun nf ip st realm uri a => match (addPassword nf ip st realm uri a).2 with
  | .ok _ => (dset st realm ((uri.map fun u => [reducedS true u]).foldl (fun d k => dset d k a) ((dget st realm).getD [])), .ok ())
  | r => (st, r)
theorem ad_no (F : AdF) (st : Store Nat) (uri : List T) (hu : ∀ u ∈ uri, (refused id ip0 u).isNone = true) (k : List Key)
    (h : dget ((dget (F id ip0 st none uri 1).1 none).getD []) k ≠ if k ∈ [uri.map (reducedS true), uri.map (reducedS false)] then some 1 else dget ((dget st none).getD []) k) : ¬AddSpec F := fun hF => by
  obtain ⟨_, _, d, h1, h2, _⟩ := (hF id ip0 st none uri 1).1 fun u hu' => ok0 (hu u hu')
  rw [h1] at h; exact h (by rw [Option.getD_some, h2 k]; congr)
theorem not_adOne : ¬AddSpec adOne := ad_no _ [] [cs "http://h/"] (by decide +kernel) [reducedS false (cs "http://h/")] (by decide +kernel)
theorem not_adNew : ¬AddSpec adNew := ad_no _ (st1 [("g", 2)]) [cs "h"] (by decide +kernel) [(none, (cs "g", [47]))] (by decide +kernel)
theorem not_adEach : ¬AddSpec adEach := ad_no _ [] [cs "g", cs "h"] (by decide +kernel) [reducedS true (cs "g")] (by decide +kernel)

abbrev UpF := (T → T) → (T → Option Bool) → List (Key × Nat) → List T → Nat → List (Key × Nat) × Except V Unit
def upOne : UpF := fun nf ip d uri a => match (updateAuth nf ip d uri a).2 with
  | .ok _ => ((uri.map (reducedS true)).foldl (fun d k => dset d k a) d, .ok ())
  | r => (d, r)
/-- An old value stays. -/
def upKeep : UpF := fun nf ip d uri a => let r := updateAuth nf ip d uri a; (r.1.map fun p => (p.1, (dget d p.1).getD p.2), r.2)
/-- Only the first URI. -/
def upFirst : UpF := fun nf ip d uri a => updateAuth nf ip d (uri.take 1) a
theorem up_no (F : UpF) (d : List (Key × Nat)) (uri : List T) (hu : ∀ u ∈ uri, (refused id ip0 u).isNone = true) (k : Key)
    (h : dget (F id ip0 d uri 1).1 k ≠ if k ∈ uri.map (reducedS true) ++ uri.map (reducedS false) then some 1 else dget d k) : ¬UpdateSpec F := fun hF => by
  obtain ⟨_, h2, _⟩ := (hF id ip0 d uri 1).1 fun u hu' => ok0 (hu u hu')
  exact h (by rw [h2 k]; congr)
theorem not_upOne : ¬UpdateSpec upOne := up_no _ [] [cs "http://h/"] (by decide +kernel) (reducedS false (cs "http://h/")) (by decide +kernel)
theorem not_upKeep : ¬UpdateSpec upKeep := up_no _ (au [("h", "/", 0)]) [cs "h"] (by decide +kernel) (none, (cs "h", [47])) (by decide +kernel)
theorem not_upFirst : ¬UpdateSpec upFirst := up_no _ [] [cs "g", cs "h"] (by decide +kernel) (none, (cs "h", [47])) (by decide +kernel)

end PyLean.CoreLibs.ValMod.Uq.Wrong

namespace PyLean.CoreLibs.ValMod.Uq

/-- The words, and the five methods -/
def PasswordStores : Prop := (∀ b t, subUri b t = true ↔ Covers b t) ∧
  ∀ A : Type, AddSpec (A := A) addPassword ∧ FindSpec (A := A) findUser ∧ DefaultSpec (A := A) findDefault ∧
    UpdateSpec (A := A) updateAuth ∧ IsAuthSpec (A := A) isAuth
theorem passwordStores : PasswordStores := ⟨covers_iff, fun _ => ⟨add_spec, findUser_spec, default_spec, update_spec, isAuth_spec⟩⟩

end PyLean.CoreLibs.ValMod.Uq
