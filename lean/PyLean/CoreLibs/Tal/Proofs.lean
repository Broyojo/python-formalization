import PyLean.CoreLibs.Tal.Laws

/-! Each function of the second part of Objects/typevarobject.c gives what its law says. -/

namespace PyLean.CoreLibs.Tal

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Gal (Made md ml)
open PyLean.CoreLibs.Cvar (step step_iff make_iff withS_bind bind_last)
open PyLean.CoreLibs.Wkr (bb sb wb w1 pb mb s1 opt_none opt_some)
open PyLean.CoreLibs.Uni (bf bf' ifd)
open PyLean.CoreLibs.Tva (Al LazyAt KindAt UnpackAt TypingAt CallerAt NameAt last ok typing_iff unpack_iff lazy_iff caller_iff name_iff other_iff kind_iff)

section
variable {O E S α β : Type} [DecidableEq O] {W : World O E S} {s : S} {y : Res E S β}
omit [DecidableEq O] in
theorem opt_pat {o : Option α} {A : Prop} {B : α → Prop} {p : L E S β} {q : α → L E S β} (h1 : A ↔ Gives p s y) (h2 : ∀ a, B a ↔ Gives (q a) s y) : Opt o A B ↔ Gives (match o with | some a => q a | none => p) s y := by
  cases o with
  | none => exact (opt_none rfl).trans h1
  | some a => exact (opt_some rfl).trans (h2 a)
theorem contains_iff {p : O} : contains_ W p s = true ↔ ∃ x ∈ W.items p s, W.typeOf x s = W.tvtType := by unfold contains_; simp
theorem each_iff {k : List O → L E S β} {K : List O → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : ∀ (l : List O) (s : S), EachAt W l s y K ↔ Gives (unpackLoop_ W l >>= k) s y
  | [], s => pb (h _ _)
  | p :: l, s => by
    unfold EachAt unpackLoop_
    refine bb (wb ?_); rw [ite_bind]
    exact if_iff (unpack_iff fun q s => bb (each_iff (K := fun r s => K (q :: r) s) (fun r s => pb (h _ _)) l s)) (pb (bb (each_iff (K := fun r s => K (p :: r) s) (fun r s => pb (h _ _)) l s)))
theorem unpacked_iff {p : O} {k : O → L E S β} {K : O → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : UnpackedAt W p s y K ↔ Gives (unpackAll_ W p >>= k) s y := by
  unfold UnpackedAt unpackAll_; refine wb ?_; rw [ite_bind]
  refine Iff.trans and_comm (Iff.trans (and_congr_right fun _ => ?_) (ifd (d := ∃ x ∈ W.items p s, W.typeOf x s = W.tvtType) contains_iff (bb (each_iff (K := fun l s => Made (W.newTuple l s) K) (fun l s => md h) _ _)) (pb (h _ _))))
  exact imp_congr_left ⟨fun a ⟨x, b, c⟩ => a x b c, fun a x b c => a ⟨x, b, c⟩⟩
omit [DecidableEq O] in
theorem value_iff {x : O} {y : Res E S O} (h : (W.al x s).value ≠ none ∨ (W.al x s).compute ≠ none) : ValueAt W x s y ↔ Gives (getValue_ W x) s y := by
  unfold ValueAt getValue_; refine w1 ?_
  cases a : (W.al x s).value with
  | some v => exact Iff.trans ⟨fun g => g.1 v rfl, fun g => ⟨fun _ e => by cases e; exact g, nofun⟩⟩ ok
  | none =>
    cases b : (W.al x s).compute with
    | none => rcases h with h | h
              · exact absurd a h
              · exact absurd b h
    | some f => exact Iff.trans ⟨fun g => g.2 f rfl rfl, fun g => ⟨nofun, fun _ _ e => by cases e; exact g⟩⟩ (ask_iff fun v s => sb ok)
theorem default_iff {x : O} {k : O → L E S β} {K : O → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : DefaultAt W x s y K ↔ Gives (Tva.paramDefault_ W.toWorld x >>= k) s y := by
  unfold DefaultAt Tva.paramDefault_; refine wb ?_; rw [ite_bind, ite_bind, ite_bind]
  refine kind_iff (wb (lazy_iff (pb (h _ _)) h)) (wb (lazy_iff (pb (h _ _)) h)) (wb (lazy_iff (pb (h _ _)) h)) (bb (ask_iff fun r s => ?_))
  rw [show s!"Expected a type param, got {r}" = "Expected a type param, got " ++ r by simp [toString]]
  exact fail_bind
theorem checks_iff {k : Unit → L E S β} {K : S → Prop} (h : ∀ s, K s ↔ Gives (k ()) s y) : ∀ (l : List O) (b : Bool) (s : S), ChecksAt W l b s y K ↔ Gives (checkLoop_ W l b >>= k) s y
  | [], _, s => pb (h _)
  | p :: l, b, s => by
    unfold ChecksAt checkLoop_
    refine bb (default_iff fun d s => ?_)
    rw [ite_bind]; refine Iff.trans and_comm (if_iff ?_ (checks_iff h l true s))
    rw [ite_bind]
    cases b with
    | false => rw [if_neg (by decide)]; exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ (checks_iff h l false s)
    | true =>
      rw [if_pos rfl]; refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ (bb (ask_iff fun r s => ?_))
      rw [show s!"non-default type parameter '{r}' follows default type parameter" = "non-default type parameter '" ++ r ++ "' follows default type parameter" by simp [toString, String.append_assoc]]
      exact fail_bind
theorem checked_iff {p : Option O} {k : Option O → L E S β} {K : Option O → S → Prop} (h : ∀ r s, K r s ↔ Gives (k r) s y) : CheckedAt W p s y K ↔ Gives (checkParams_ W p >>= k) s y := by
  unfold CheckedAt checkParams_
  cases p with
  | none => exact (opt_none rfl).trans (pb (h _ _))
  | some p =>
    refine (opt_some rfl).trans (wb ?_); rw [ite_bind]
    exact ifd (d := W.items p s = []) List.length_eq_zero_iff (pb (h _ _)) (bb (checks_iff (fun s => pb (h _ _)) _ _ _))
theorem new_iff {n v : O} {p q : Option O} {y : Res E S O} : NewAt W n v p q s y ↔ Gives (newImpl_ W n v p q) s y := by
  unfold NewAt newImpl_
  refine wb (pb ?_)
  have key : ∀ (c : Option O) (s : S), ((q = none ∨ q = some W.none → CallerAt W.toWorld s fun m => Made (W.newAl ⟨n, n, c, none, some v, some m⟩ s) fun x s => y = (.ok x, s)) ∧
      ∀ r, q = some r → r ≠ W.none → (W.isStr r s = false → y = (.error (.new "TypeError" "qualname must be a string"), s)) ∧ (W.isStr r s = true → CallerAt W.toWorld s fun m => Made (W.newAl ⟨n, r, c, none, some v, some m⟩ s) fun x s => y = (.ok x, s))) ↔
      Gives (withS fun s => let r := q.getD W.none
        if r = W.none then alloc_ W n n c none (some v) (some (Tva.caller_ W.toWorld s))
        else if W.isStr r s = false then fail "TypeError" "qualname must be a string"
        else alloc_ W n r c none (some v) (some (Tva.caller_ W.toWorld s))) s y := by
    intro c s; refine w1 ?_; dsimp only
    have a (r : O) : (CallerAt W.toWorld s fun m => Made (W.newAl ⟨n, r, c, none, some v, some m⟩ s) fun x s => y = (.ok x, s)) ↔ Gives (alloc_ W n r c none (some v) (some (Tva.caller_ W.toWorld s))) s y := caller_iff.trans ml
    cases q with
    | none => rw [if_pos (show (none : Option O).getD W.none = W.none from rfl)]; exact Iff.trans ⟨fun g => g.1 (.inl rfl), fun g => ⟨fun _ => g, nofun⟩⟩ (a n)
    | some r =>
      show _ ↔ Gives (if r = W.none then _ else if W.isStr r s = false then _ else _) s y
      by_cases e : r = W.none
      · rw [if_pos e]; exact Iff.trans ⟨fun g => g.1 (.inr (by rw [e])), fun g => ⟨fun _ => g, fun _ z w => by cases z; exact absurd e w⟩⟩ (a n)
      · rw [if_neg e]
        refine Iff.trans ⟨fun g => g.2 r rfl e, fun g => ⟨fun z => (z.elim nofun fun z => absurd (Option.some.inj z) e), fun _ z _ => by cases z; exact g⟩⟩ (bf' gives_fail (a r))
  cases p with
  | none => rw [if_neg (by simp)]; exact Iff.trans ⟨fun g => g.2 nofun, fun g => ⟨fun ⟨_, z, _⟩ => (nomatch z), fun _ => g⟩⟩ (checked_iff key)
  | some p =>
    dsimp only
    by_cases t : W.isTuple p s = false
    · rw [if_pos t]; exact Iff.trans ⟨fun g => g.1 ⟨p, rfl, t⟩, fun g => ⟨fun _ => g, fun z => by have := z p rfl; rw [t] at this; cases this⟩⟩ gives_fail
    · rw [if_neg t]; exact Iff.trans ⟨fun g => g.2 fun _ z => (by cases z; exact (Bool.not_eq_false _).mp t), fun g => ⟨fun ⟨_, z, w⟩ => (by cases z; exact absurd w t), fun _ => g⟩⟩ (checked_iff key)
omit [DecidableEq O] in
theorem args_iff {n : String} {c a : O} {k : Option O} {y : Res E S O} : ArgsAt W n c a k s y ↔ Gives (callArgs_ W n c a k) s y := ask_iff fun _ _ => ask_iff fun _ _ => wb (md fun _ _ => ask_last)
theorem convert_none {p : Option O} : convert_ W p s = none ↔ p = none ∨ p = some W.none ∨ ∃ t, p = some t ∧ W.isTuple t s = true ∧ W.items t s = [] := by
  unfold convert_
  cases p with
  | none => simp
  | some p => simp; exact Classical.or_iff_not_imp_left.symm
end

theorem law : Law fns where
  contains _ _ _ := contains_iff
  unpackAll _ _ _ _ := last (unpacked_iff fun _ _ => ok)
  getValue _ _ _ _ h := value_iff h
  repr _ _ _ _ := w1 ok
  value _ _ _ _ h := value_iff h
  evValue W x s y h := by
    show _ ↔ Gives (evValue_ W x) s y
    unfold evValue_; refine w1 ?_
    cases b : (W.al x s).compute with
    | some f => exact Iff.trans ⟨fun g => g.1 f rfl, fun g => ⟨fun _ e => by cases e; exact g, nofun⟩⟩ ok
    | none =>
      cases a : (W.al x s).value with
      | none => rcases h with h | h
                · exact absurd a h
                · exact absurd b h
      | some v => exact Iff.trans ⟨fun g => g.2 v rfl rfl, fun g => ⟨nofun, fun _ _ e => by cases e; exact g⟩⟩ ml
  parameters _ _ _ _ := w1 (opt_iff ml fun _ => last (unpacked_iff fun _ _ => ok))
  typeParams _ _ _ _ := w1 (opt_iff ml fun _ => ok)
  module _ _ _ _ := w1 (opt_pat (opt_iff ok fun _ => opt_pat ok fun _ => ok) fun _ => ok)
  setModule _ _ _ _ _ := s1
  checkParams _ _ _ _ := last (checked_iff fun _ _ => ok)
  convert W p s := by
    refine ⟨convert_none, fun h => ?_⟩
    show convert_ W p s = p
    have h : convert_ W p s ≠ none := h
    unfold convert_ at h ⊢
    cases p with
    | none => rfl
    | some p => dsimp only at h ⊢; split at h
                · exact absurd rfl h
                · next q => rw [if_neg q]
  alloc _ _ _ _ _ _ _ _ _ := ml
  reduce _ _ _ _ := w1 ok
  subscript _ _ _ _ _ := w1 (by
    rename_i W x a s y
    cases h : (W.al x s).params with
    | none => rw [if_pos rfl]; exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun n => absurd rfl n⟩⟩ gives_fail
    | some p => rw [if_neg (by simp)]; exact Iff.trans ⟨fun g => g.2 nofun, fun g => ⟨nofun, fun _ => g⟩⟩ ask_last)
  newImpl _ _ _ _ _ _ _ := new_iff
  new _ _ _ _ _ _ _ := name_iff new_iff
  make W n p f s y := by
    refine Iff.trans ?_ (w1 Iff.rfl)
    have e : convert_ W (some p) s = if p = W.none ∨ (W.isTuple p s = true ∧ W.items p s = []) then none else some p := by unfold convert_; simp
    rw [e]
    by_cases h : p = W.none ∨ (W.isTuple p s = true ∧ W.items p s = [])
    · rw [if_pos h]; exact Iff.trans ⟨fun g => g.1 h, fun g => ⟨fun _ => g, fun n => absurd h n⟩⟩ ml
    · rw [if_neg h]; exact Iff.trans ⟨fun g => g.2 h, fun g => ⟨fun n => absurd n h, fun _ => g⟩⟩ ml
  callArgs _ _ _ _ _ _ _ := args_iff
  initSubclass _ _ _ _ _ _ := args_iff
  classGetitem _ _ _ _ _ _ := args_iff
  subscriptGeneric _ _ _ _ := w1 (opt_iff gives_fail fun _ => unpacked_iff fun _ _ => last (typing_iff fun _ _ => ok))

end PyLean.CoreLibs.Tal
