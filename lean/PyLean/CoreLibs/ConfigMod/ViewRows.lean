import PyLean.CoreLibs.ConfigMod.Rows
import PyLean.CoreLibs.ConfigMod.Refute

/-! `items` with and without a section, `getint` and `getfloat`, and the constructor with UNNAMED_SECTION as the default section. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

/-! ### `items` -/

section
variable {ω U F I : Type} [DecidableEq U] (W : World ω U F I) (C : Conf U)
/-- The pairs are the keys, in order, each with the proxy that the parser has for it. -/
inductive PairsOf (s : St ω U) : List (Obj U) → List (Obj U × Proxy U) → Prop
  | nil : PairsOf s [] []
  | cons (k p ks l) : s.proxies.lookup k = some p → PairsOf s ks l → PairsOf s (k :: ks) ((k, p) :: l)
theorem pairs_eq (s : St ω U) : ∀ ks : List (Obj U), (∀ k ∈ ks, k = C.dflt ∨ (s.sections.lookup k).isSome = true) →
    (∃ l, PairsOf s ks l ∧ viewPairs C ks s = (.ok l, s)) ∨ ∃ a k b, ks = a ++ k :: b ∧ s.proxies.lookup k = none ∧ (∀ x ∈ a, s.proxies.lookup x ≠ none) ∧ viewPairs C ks s = (.error (.key k), s)
  | [], _ => .inl ⟨[], .nil, rfl⟩
  | k :: ks, h => by
    have hk : ¬ (k ≠ C.dflt ∧ (s.sections.lookup k).isNone = true) := by
      rintro ⟨h1, h2⟩
      rcases h k (by simp) with e | e
      · exact h1 e
      · cases q : s.sections.lookup k <;> simp [q] at e h2
    have hv : ∀ {β : Type} (R : Out (Exc U) (St ω U) β) (K : List (Obj U × Proxy U) → St ω U → Prop), Then (viewPairs C (k :: ks) s) R K ↔ match s.proxies.lookup k with
        | none => R = (.error (.key k), s)
        | some p => Then (viewPairs C ks s) R fun l s => K ((k, p) :: l) s := by
      intro β R K
      conv => lhs; unfold viewPairs
      rw [then_bind, ← getItem_iff]; unfold GetItemIs; rw [if_neg hk]
      cases s.proxies.lookup k with
      | none => exact Iff.rfl
      | some p => dsimp only; rw [then_bind]; exact then_congr fun l s => then_pure ..
    cases q : s.proxies.lookup k with
    | none =>
      refine .inr ⟨[], k, ks, rfl, q, by simp, ?_⟩
      symm; rw [← then_last, hv, q]
    | some p =>
      rcases pairs_eq s ks fun x m => h x (by simp [m]) with ⟨l, h1, h2⟩ | ⟨a, x, b, h1, h2, h3, h4⟩
      · refine .inl ⟨_, .cons k p ks l q h1, ?_⟩
        symm; rw [← then_last, hv, q]; dsimp only; rw [h2, then_ok]
      · refine .inr ⟨k :: a, x, b, by rw [h1]; rfl, h2, ?_, ?_⟩
        · intro y m; rcases List.mem_cons.1 m with rfl | m
          · rw [q]; simp
          · exact h3 y m
        · symm; rw [← then_last, hv, q]; dsimp only; rw [h4, then_error]
end
/-- `items(section)`: the list for that section. `items()`: a view of the parser, made without a look at `raw`, `vars` or the parser. Iterating the view gives the
default section and then the sections in their order, each with the proxy that `parser[key]` is; a key without a proxy is a KeyError(key), the first one. -/
def ItemsRow : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (C : Conf U) (n : Nat) (raw : Bool) (vars : Obj U),
  (∀ sec, Exact (fun s R => ItemsAre W C (interpolate W C n) n sec raw vars s R fun l s => R = (.ok (.list l), s)) (items W C n (some sec) raw vars)) ∧
  ∀ s : St ω U, items W C n none raw vars s = (.ok .view, s) ∧
    ((∃ l, PairsOf s (C.dflt :: s.sections.map (·.1)) l ∧ viewList C s = (.ok l, s)) ∨
      ∃ (a : List (Obj U)) (k : Obj U) (b : List (Obj U)), C.dflt :: s.sections.map (·.1) = a ++ k :: b ∧ s.proxies.lookup k = none ∧ (∀ x ∈ a, s.proxies.lookup x ≠ none) ∧ viewList C s = (.error (.key k), s))
theorem itemsRow_proven : ItemsRow := by
  intro ω U F I _ W C n raw vars
  refine ⟨fun sec s R => ?_, fun s => ⟨rfl, pairs_eq C s _ fun k m => ?_⟩⟩
  · refine (items_iff ..).trans ?_; unfold items; refine Iff.trans ?_ (then_last ..); dsimp only; rw [then_bind]; exact then_congr fun l s => by rw [then_pure]
  · rcases List.mem_cons.1 m with h | h
    · exact .inl h
    · exact .inr ((isSome_mem ..).2 h)

/-! ### `getint` and `getfloat` -/

/-- An outside like `W0`, where int() gives 1 and float() gives 2. -/
def W3 : World PStr Empty Unit Unit := { W0 with int := fun _ s => (.ok (.int 1), s.ext), float := fun _ s => (.ok (.int 2), s.ext) }
/-- `getint` is `_get_conv` with int(), `getfloat` with float(); refuted: the one with the call of the other, and either one that gives what `get` gives. -/
def NumberRow : Prop := (∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (get : Obj U → Obj U → Bool → Obj U → Option (Obj U) → M ω U (Obj U)) (sec opt : Obj U) (raw : Bool) (vars : Obj U)
    (fallback : Option (Obj U)),
  Exact (ConvIs W get (fun v => run (W.int v)) sec opt raw vars fallback) (getInt W get sec opt raw vars fallback) ∧
  Exact (ConvIs W get (fun v => run (W.float v)) sec opt raw vars fallback) (getFloat W get sec opt raw vars fallback)) ∧
  let get : Obj Empty → Obj Empty → Bool → Obj Empty → Option (Obj Empty) → M PStr Empty (Obj Empty) := fun _ _ _ _ _ => pure (.str (cs "3"))
  ¬ Exact (ConvIs W3 get (fun v => run (W3.int v)) .none .none false .none none) (getFloat W3 get .none .none false .none none) ∧
  ¬ Exact (ConvIs W3 get (fun v => run (W3.float v)) .none .none false .none none) (getInt W3 get .none .none false .none none) ∧
  ¬ Exact (ConvIs W3 get (fun v => run (W3.int v)) .none .none false .none none) (get .none .none false .none none) ∧
  ¬ Exact (ConvIs W3 get (fun v => run (W3.float v)) .none .none false .none none) (get .none .none false .none none)
theorem numberRow_proven : NumberRow := by
  refine ⟨fun _ _ _ _ _ W get a b c d e => ⟨conv_iff W get _ a b c d e, conv_iff W get _ a b c d e⟩, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (have := (conv_iff ..).1 ((h (st0 .plain []) _).2 rfl); revert this; decide +kernel)

/-! ### The constructor -/

/-- The AttributeError for the attribute that `__init__` sets last. -/
def notReady {ω U F I : Type} (W : World ω U F I) : Exc U := excOf "AttributeError" ("'" ++ W.className ++ "' object has no attribute '_allow_unnamed_section'")
/-- `_read_defaults` of a ConfigParser. -/
def cpDefaults {ω U F I : Type} [DecidableEq U] (W : World ω U F I) (n : Nat) (C : Conf U) (d : Obj U) : M ω U Unit := cpReadDefaults C (readDict1 W C (cpAddSection W C) (cpSet W C) n) d
/-- `__init__` exactly; and for a ConfigParser whose default section is UNNAMED_SECTION, whether or not that is allowed, the reading of defaults that are true is
an AttributeError, before anything is asked of them but their truth. -/
def InitBoth : Prop := InitRow ∧ ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (dfltInterp : Interp) (n : Nat) (a : Args U),
  (∀ c m, c = "DuplicateSectionError" ∨ c = "ValueError" → W.isPy c (.named "AttributeError" m) = false) → a.dflt = .unnamed →
  Exact (InitIs W dfltInterp (fun _ _ => raise (notReady W)) a) (init W dfltInterp (cpDefaults W (n + 1)) a)
theorem not_ready {ω U F I : Type} [DecidableEq U] (W : World ω U F I) (n : Nat) (C : Conf U) (hi : ∀ c m, c = "DuplicateSectionError" ∨ c = "ValueError" → W.isPy c (.named "AttributeError" m) = false)
    (hd : C.dflt = .unnamed) (hr : C.ready = false) (d : Obj U) (s : St ω U) : cpDefaults W (n + 1) C d s = (.error (notReady W), s) := by
  have h1 : ∀ s : St ω U, cpAddSection W C .unnamed s = (.error (notReady W), s) := by
    intro s; symm; rw [← cpAdd_iff]; unfold TypesIs; rw [if_pos ⟨rfl, by simp [hr]⟩]; rfl
  have h2 : ∀ s : St ω U, readDict1 W C (cpAddSection W C) (cpSet W C) (n + 1) .unnamed d s = (.error (notReady W), s) := by
    intro s; symm; rw [← then_last]; unfold readDict1 dictSections nextIn
    rw [then_bind, then_pure]; dsimp only
    rw [then_bind, if_neg (by simp), then_pure, then_bind, then_try, h1, tries_error]
    have e : ∀ c, c = "DuplicateSectionError" ∨ c = "ValueError" → isA W c (notReady W) = false := fun c h => hi c _ h
    rw [e _ (.inl rfl), e _ (.inr rfl)]; simp
  symm; unfold cpDefaults; rw [← cpDefaults_iff]
  refine ⟨_, rfl, ?_⟩
  rw [hd, h2]
theorem initBoth_proven : InitBoth := by
  refine ⟨initRow_proven, fun ω U F I _ W i n a hi hd s R => ?_⟩
  rw [← init_iff]
  have : ∀ s, cpDefaults W (n + 1) { a.conf with ready := false } a.defaults s = (.error (notReady W), s) := not_ready W n { a.conf with ready := false } hi hd rfl a.defaults
  unfold InitIs; simp only [this]; exact Iff.rfl

/-- A new ConfigParser is made, or the exception is about its arguments: the constructor never asks for an attribute that the parser does not have yet. -/
def InitComplete : Prop := ∀ (ω U F I : Type) [DecidableEq U] (W : World ω U F I) (n : Nat) (a : Args U) (s s1 : St ω U), a.allowUnnamed = true →
  init W .basic (cpDefaults W (n + 1)) a s ≠ (.error (notReady W), s1)
/-- `r` is the exception `e`. -/
def raises {E A : Type} [DecidableEq E] (r : Except E A) (e : E) : Bool := match r with | .error x => decide (x = e) | .ok _ => false
theorem of_raises {E A S : Type} [DecidableEq E] : ∀ (r : Except E A × S) (e : E), raises r.1 e = true → r = (.error e, r.2)
  | (.error x, s), e, h => by have := of_decide_eq_true h; rw [this]
  | (.ok _, _), _, h => by simp [raises] at h
def args1 : Args Unit := { dflt := .unnamed, allowUnnamed := true, defaults := .other () }
theorem initComplete_refuted : ¬ InitComplete := fun h =>
  h PStr Unit Unit Unit W1 0 args1 { ext := [] } _ rfl (of_raises (init W1 .basic (cpDefaults W1 1) args1 { ext := [] }) _ (by decide +kernel))
end PyLean.CoreLibs.ConfigMod
