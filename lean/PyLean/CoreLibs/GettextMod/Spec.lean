import PyLean.CoreLibs.GettextMod.Base

/-!
The exact outcomes of the functions of `Base.lean`. `Then m r k`: an exception of the step `m` is the outcome `r`, in the state it leaves, and after a
value `k` holds of it. `TryIs m C r H K`: an exception of the class `C` goes on with `H`, another is the outcome, a value goes on with `K`.
-/

namespace PyLean.CoreLibs.GettextMod

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run pure_run raise_run)

section
variable {σ V : Type} [DecidableEq V] (W : World σ V)

theorem get_then {α β : Type} {f : σ → α} {k : α → EM σ β} {s : σ} {r : Py β × σ} : r = (getS f >>= k) s ↔ r = k (f s) s := Iff.rfl

/-- `stacklevel`: 2 and one more for each caller that is in the module, up to the first that is not; the outermost frame does not count. -/
def levelOf (frames : List Bool) : Nat := 2 + (frames.dropLast.takeWhile id).length
theorem stacklevel_eq : ∀ (l : List Bool) (k : Nat), stacklevel k l = k + (l.dropLast.takeWhile id).length
  | [], k => rfl
  | [_], k => rfl
  | b :: c :: l, k => by
    have := stacklevel_eq (c :: l) (k + 1)
    cases b
    · simp [stacklevel]
    · simp only [stacklevel, if_true, this, List.dropLast_cons_cons, List.takeWhile_cons, id, List.length_cons]; omega

/-- `_as_int2(n)`: what `operator.index(n)` gives. For a TypeError of it a DeprecationWarning, and `n` as it is. -/
def AsInt2Is (inner : Nat) (n : V) (s : σ) (r : Py V × σ) : Prop :=
  TryIs (W.index n s) (W.isA · "TypeError") r
    (fun s => Then (W.className n s) r fun name s' =>
      Then (W.warn ("Plural value must be an integer, got " ++ name) (levelOf (List.replicate inner true ++ W.frames s)) s') r fun _ s => r = (.ok n, s))
    fun v s => r = (.ok v, s)
/-- `_as_int(n)`: a TypeError of `round(n)` becomes the TypeError with the name of the class; then as `_as_int2`. -/
def AsIntIs (inner : Nat) (n : V) (s : σ) (r : Py V × σ) : Prop :=
  TryIs (W.round n s) (W.isA · "TypeError") r
    (fun s => Then (W.className n s) r fun name s => r = (.error (.typeError ("Plural value must be an integer, got " ++ name)), s))
    fun _ s => AsInt2Is W (inner + 1) n s r

theorem asInt2_iff (inner : Nat) (n : V) (s : σ) (r : Py V × σ) : AsInt2Is W inner n s r ↔ r = asInt2 W inner n s := by
  refine try_iff (fun s => ?_) fun _ _ => Iff.rfl
  rw [get_then, stacklevel_eq]
  exact then_iff fun _ _ => then_iff fun _ _ => Iff.rfl
theorem asInt_iff (inner : Nat) (n : V) (s : σ) (r : Py V × σ) : AsIntIs W inner n s r ↔ r = asInt W inner n s :=
  try_iff (fun _ => then_iff fun _ _ => Iff.rfl) fun _ _ => asInt2_iff W _ _ _ _

/-- If `self._fallback` is true, the outcome is that of its method `name`; it is read again for that. Else `K`. -/
def ViaIs (self : V) (name : String) (args : List V) (s : σ) (r : Py V × σ) (K : σ → Prop) : Prop :=
  Then (W.attr self "_fallback" s) r fun f s => Then (W.truth f s) r fun b s =>
    (b = true → Then (W.attr self "_fallback" s) r fun f s => r = W.call f name args s) ∧ (b = false → K s)
theorem via_iff {self : V} {name : String} {args : List V} {s : σ} {r : Py V × σ} {K : σ → Prop} {k : EM σ V} (h : ∀ s, K s ↔ r = k s) :
    ViaIs W self name args s r K ↔ r = viaFallback W self name args k s :=
  then_iff fun _ _ => then_iff fun _ _ => bool_iff (then_iff fun _ _ => Iff.rfl) (h _)

/-- `msgid1` if `n == 1`, else `msgid2`. -/
def OneIs (msgid1 msgid2 n : V) (s : σ) (r : Py V × σ) : Prop :=
  Then (W.eqOne n s) r fun b s => (b = true → r = (.ok msgid1, s)) ∧ (b = false → r = (.ok msgid2, s))
theorem one_iff (a b n : V) (s : σ) (r : Py V × σ) : OneIs W a b n s r ↔ r = (do if ← W.eqOne n then pure a else pure b : EM σ V) s :=
  then_iff fun _ _ => bool_iff Iff.rfl Iff.rfl
/-- The same for the `n` that `_as_int2` gives. -/
def GermanicIs (inner : Nat) (msgid1 msgid2 n : V) (s : σ) (r : Py V × σ) : Prop :=
  ∃ m, AsInt2Is W inner n s m ∧ Then m r fun n s => OneIs W msgid1 msgid2 n s r
theorem germanic_iff (inner : Nat) (a b n : V) (s : σ) (r : Py V × σ) : GermanicIs W inner a b n s r ↔ r = germanic W inner a b n s := by
  unfold GermanicIs
  simp only [asInt2_iff, exists_eq_left]
  exact then_iff fun _ _ => one_iff W _ _ _ _ _

def NullInitIs (dict self fp : V) (s : σ) (r : Py V × σ) : Prop :=
  Then (W.setattr self "_info" dict s) r fun _ s => Then (W.setattr self "_charset" W.none s) r fun _ s =>
  Then (W.setattr self "_fallback" W.none s) r fun _ s =>
    (fp ≠ W.none → Then (W.call self "_parse" [fp] s) r fun _ s => r = (.ok W.none, s)) ∧ (¬ fp ≠ W.none → r = (.ok W.none, s))
theorem nullInit_iff (d self fp : V) (s : σ) (r : Py V × σ) : NullInitIs W d self fp s r ↔ r = nullInit W d self fp s :=
  then_iff fun _ _ => then_iff fun _ _ => then_iff fun _ _ => prop_iff (then_iff fun _ _ => Iff.rfl) Iff.rfl

def NullAddIs (self fallback : V) (s : σ) (r : Py V × σ) : Prop :=
  Then (W.attr self "_fallback" s) r fun f s => Then (W.truth f s) r fun b s =>
    (b = true → Then (W.attr self "_fallback" s) r fun f s => Then (W.call f "add_fallback" [fallback] s) r fun _ s => r = (.ok W.none, s)) ∧
    (b = false → Then (W.setattr self "_fallback" fallback s) r fun _ s => r = (.ok W.none, s))
theorem nullAdd_iff (self f : V) (s : σ) (r : Py V × σ) : NullAddIs W self f s r ↔ r = nullAdd W self f s :=
  then_iff fun _ _ => then_iff fun _ _ => bool_iff (then_iff fun _ _ => then_iff fun _ _ => Iff.rfl) (then_iff fun _ _ => Iff.rfl)

def NullGettextIs (self message : V) (s : σ) (r : Py V × σ) : Prop := ViaIs W self "gettext" [message] s r fun s => r = (.ok message, s)
def NullNgettextIs (self msgid1 msgid2 n : V) (s : σ) (r : Py V × σ) : Prop :=
  ViaIs W self "ngettext" [msgid1, msgid2, n] s r fun s => GermanicIs W 1 msgid1 msgid2 n s r
def NullPgettextIs (self context message : V) (s : σ) (r : Py V × σ) : Prop := ViaIs W self "pgettext" [context, message] s r fun s => r = (.ok message, s)
def NullNpgettextIs (self context msgid1 msgid2 n : V) (s : σ) (r : Py V × σ) : Prop :=
  ViaIs W self "npgettext" [context, msgid1, msgid2, n] s r fun s => GermanicIs W 1 msgid1 msgid2 n s r

/-- One name after the other: the attribute of `self`, then the builtin. -/
def AllIs (self : V) : List String → σ → (Py V × σ → Prop)
  | [], s, r => r = (.ok W.none, s)
  | name :: l, s, r => Then (W.attr self name s) r fun f s => Then (W.setBuiltin name f s) r fun _ s => AllIs self l s r
/-- `self.gettext` as `_`; then, if there are names, those of the four that are among them, in some order. -/
def NullInstallIs (self names : V) (s : σ) (r : Py V × σ) : Prop :=
  Then (W.attr self "gettext" s) r fun f s => Then (W.setBuiltin "_" f s) r fun _ s =>
    (names ≠ W.none → Then (W.setOf names s) r fun l s => ∃ l', (∀ x, x ∈ l' ↔ x ∈ ["gettext", "ngettext", "npgettext", "pgettext"] ∧ x ∈ l) ∧
      l' = W.order (["gettext", "ngettext", "npgettext", "pgettext"].filter (· ∈ l)) ∧ AllIs W self l' s r) ∧
    (¬ names ≠ W.none → r = (.ok W.none, s))
theorem all_iff (self : V) : ∀ (l : List String) (s : σ) (r : Py V × σ), AllIs W self l s r ↔ r = installAll W self l s
  | [], _, _ => Iff.rfl
  | _ :: l, _, _ => then_iff fun _ _ => then_iff fun _ _ => all_iff self l _ _
theorem nullInstall_iff (self names : V) (s : σ) (r : Py V × σ) : NullInstallIs W self names s r ↔ r = nullInstall W self names s := by
  refine then_iff fun _ _ => then_iff fun _ _ => prop_iff (then_iff fun l _ => ?_) Iff.rfl
  constructor
  · rintro ⟨_, _, rfl, h⟩; exact (all_iff W self _ _ r).1 h
  · exact fun h => ⟨_, fun x => by rw [(W.order_perm _).mem_iff, List.mem_filter]; simp, rfl, (all_iff W self _ _ r).2 h⟩

/-- A singular message: what the catalog has for the key; if nothing, what it has for the key with `self.plural(1)`; if nothing, the fallback;
without one the message. -/
def Lookup1Is (self key : V) (name : String) (args : List V) (message : V) (s : σ) (r : Py V × σ) : Prop :=
  let rest (s : σ) : Prop := ViaIs W self name args s r fun s => r = (.ok message, s)
  Then (W.attr self "_catalog" s) r fun c s => Then (W.get c (.one key) s) r fun t s =>
    (∀ v, t = some v → r = (.ok v, s)) ∧
    (t = none → Then (W.attr self "_catalog" s) r fun c s => Then (W.call self "plural" [W.int 1] s) r fun p s => Then (W.get c (.pair key p) s) r fun t s =>
      (∀ v, t = some v → r = (.ok v, s)) ∧ (t = none → rest s))
theorem lookup1_iff (self key : V) (name : String) (args : List V) (message : V) (s : σ) (r : Py V × σ) :
    Lookup1Is W self key name args message s r ↔ r = lookup1 W self key name args message s := by
  refine then_iff fun c s => then_iff fun t s => ?_
  have v : ∀ s, (ViaIs W self name args s r fun s => r = (.ok message, s)) ↔ r = viaFallback W self name args (pure message) s := fun s => via_iff W fun _ => Iff.rfl
  cases t with
  | some t => exact ⟨fun h => h.1 t rfl, fun h => ⟨fun _ e => by cases e; exact h, nofun⟩⟩
  | none =>
    have e : ∀ s, (Then (W.attr self "_catalog" s) r fun c s => Then (W.call self "plural" [W.int 1] s) r fun p s => Then (W.get c (.pair key p) s) r fun t s =>
        (∀ v, t = some v → r = (.ok v, s)) ∧ (t = none → ViaIs W self name args s r fun s => r = (.ok message, s))) ↔
        r = ((do let c ← W.attr self "_catalog"; let p ← W.call self "plural" [W.int 1]; let t ← W.get c (.pair key p)
                 match t with | some t => pure t | none => viaFallback W self name args (pure message) : EM σ V)) s := fun s =>
      then_iff fun _ _ => then_iff fun _ _ => then_iff fun t s => by
        cases t with
        | some t => exact ⟨fun h => h.1 t rfl, fun h => ⟨fun _ e => by cases e; exact h, nofun⟩⟩
        | none => exact ⟨fun h => (v s).1 (h.2 rfl), fun h => ⟨nofun, fun _ => (v s).2 h⟩⟩
    refine ⟨fun h => ((e s).1 (h.2 rfl)).trans ?_, fun h => ⟨nofun, fun _ => (e s).2 (h.trans ?_)⟩⟩ <;>
    · simp only [bind_run]
      rcases W.attr self "_catalog" s with ⟨_ | c, s⟩ <;> dsimp only
      rcases W.call self "plural" [W.int 1] s with ⟨_ | p, s⟩ <;> dsimp only
      rcases W.get c (.pair key p) s with ⟨_ | _ | _, _⟩ <;> rfl

/-- A plural message: `catalog[(key, self.plural(n))]`; a KeyError, of the catalog or of `plural`, gives the fallback, and without one `msgid1` if
`n == 1`, else `msgid2`; `n` is taken as it is. -/
def LookupNIs (self key n : V) (name : String) (args : List V) (msgid1 msgid2 : V) (s : σ) (r : Py V × σ) : Prop :=
  ∃ m, (Then (W.attr self "_catalog" s) m fun c s => Then (W.call self "plural" [n] s) m fun p s => m = W.item c (.pair key p) s) ∧
    TryIs m (W.isA · "KeyError") r (fun s => ViaIs W self name args s r fun s => OneIs W msgid1 msgid2 n s r) fun v s => r = (.ok v, s)
theorem lookupN_iff (self key n : V) (name : String) (args : List V) (a b : V) (s : σ) (r : Py V × σ) :
    LookupNIs W self key n name args a b s r ↔ r = lookupN W self key n name args a b s := by
  unfold LookupNIs
  have e : ∀ m : Py V × σ, (Then (W.attr self "_catalog" s) m fun c s => Then (W.call self "plural" [n] s) m fun p s => m = W.item c (.pair key p) s) ↔
      m = (do let c ← W.attr self "_catalog"; let p ← W.call self "plural" [n]; W.item c (.pair key p) : EM σ V) s :=
    fun m => then_iff fun _ _ => then_iff fun _ _ => Iff.rfl
  simp only [e, exists_eq_left]
  exact try_iff (fun _ => via_iff W fun _ => one_iff W _ _ _ _ _) fun _ _ => Iff.rfl

def GnuGettextIs (self message : V) (s : σ) (r : Py V × σ) : Prop := Lookup1Is W self message "gettext" [message] message s r
def GnuNgettextIs (self msgid1 msgid2 n : V) (s : σ) (r : Py V × σ) : Prop := LookupNIs W self msgid1 n "ngettext" [msgid1, msgid2, n] msgid1 msgid2 s r
/-- The key is `self.CONTEXT % (context, message)`; the fallback gets the two of them. -/
def GnuPgettextIs (self context message : V) (s : σ) (r : Py V × σ) : Prop :=
  Then (W.attr self "CONTEXT" s) r fun f s => Then (W.format f context message s) r fun key s =>
    Lookup1Is W self key "pgettext" [context, message] message s r
def GnuNpgettextIs (self context msgid1 msgid2 n : V) (s : σ) (r : Py V × σ) : Prop :=
  Then (W.attr self "CONTEXT" s) r fun f s => Then (W.format f context msgid1 s) r fun key s =>
    LookupNIs W self key n "npgettext" [context, msgid1, msgid2, n] msgid1 msgid2 s r

/-! ### The module functions -/

def ModInstallIs (domain localedir names : V) (s : σ) (r : Py V × σ) : Prop :=
  Then (W.translation domain localedir true s) r fun t s => Then (W.call t "install" [names] s) r fun _ s => r = (.ok W.none, s)
def TextdomainIs (domain : V) (s : σ) (r : Py V × σ) : Prop :=
  (domain = W.none → r = (.ok (W.domain s), s)) ∧ (domain ≠ W.none → r = (.ok (W.domain (W.setDomain domain s)), W.setDomain domain s))
theorem textdomain_none (s : σ) : textdomain W W.none s = (.ok (W.domain s), s) := by
  have : textdomain W W.none = getS W.domain := ite_eq_right (fun h => h rfl)
  rw [this]; rfl
theorem textdomain_set {d : V} (c : d ≠ W.none) (s : σ) : textdomain W d s = (.ok (W.domain (W.setDomain d s)), W.setDomain d s) := by
  have : textdomain W d = fun s => (.ok (W.domain (W.setDomain d s)), W.setDomain d s) := ite_eq_left c
  rw [this]
theorem textdomain_iff (d : V) (s : σ) (r : Py V × σ) : TextdomainIs W d s r ↔ r = textdomain W d s := by
  by_cases c : d = W.none
  · subst c; rw [textdomain_none]; exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun c => absurd rfl c⟩⟩
  · rw [textdomain_set W c]; exact ⟨fun h => h.2 c, fun h => ⟨fun h => absurd h c, fun _ => h⟩⟩
def BindIs (domain localedir : V) (s : σ) (r : Py V × σ) : Prop :=
  (localedir ≠ W.none → Then (W.dirSet domain localedir s) r fun _ s => r = W.dirGet domain (W.defaultDir s) s) ∧
  (¬ localedir ≠ W.none → r = W.dirGet domain (W.defaultDir s) s)
theorem bind_iff (d l : V) (s : σ) (r : Py V × σ) : BindIs W d l s r ↔ r = bindtextdomain W d l s := by
  unfold BindIs bindtextdomain
  by_cases c : l ≠ W.none
  · simp only [c, not_true, true_implies, false_implies, and_true, ne_eq, not_false_eq_true]
    exact then_iff fun _ _ => Iff.rfl
  · simp only [c, not_false_eq_true, true_implies, false_implies, true_and]; exact Iff.rfl
/-- The translation of a domain in the directory bound to it, None if none is; an OSError of either step goes on with `H`. -/
def InDomainIs (domain : V) (s : σ) (r : Py V × σ) (H : σ → Prop) (K : V → σ → Prop) : Prop :=
  ∃ m, (Then (W.dirGet domain W.none s) m fun d s => m = W.translation domain d false s) ∧ TryIs m (W.isA · "OSError") r H K
theorem inDomain_iff {domain : V} {s : σ} {r : Py V × σ} {H : σ → Prop} {K : V → σ → Prop} {h : EM σ V} {k : V → EM σ V} (hH : ∀ s, H s ↔ r = h s)
    (hK : ∀ t s, K t s ↔ r = k t s) : InDomainIs W domain s r H K ↔ r = inDomain W domain h k s := by
  unfold InDomainIs
  have e : ∀ m : Py V × σ, (Then (W.dirGet domain W.none s) m fun d s => m = W.translation domain d false s) ↔
      m = (do let d ← W.dirGet domain W.none; W.translation domain d false : EM σ V) s := fun m => then_iff fun _ _ => Iff.rfl
  simp only [e, exists_eq_left]
  exact try_iff hH hK

def DgettextIs (domain message : V) (s : σ) (r : Py V × σ) : Prop :=
  InDomainIs W domain s r (fun s => r = (.ok message, s)) fun t s => r = W.call t "gettext" [message] s
def DngettextIs (inner : Nat) (domain msgid1 msgid2 n : V) (s : σ) (r : Py V × σ) : Prop :=
  InDomainIs W domain s r (fun s => GermanicIs W inner msgid1 msgid2 n s r) fun t s => r = W.call t "ngettext" [msgid1, msgid2, n] s
def DpgettextIs (domain context message : V) (s : σ) (r : Py V × σ) : Prop :=
  InDomainIs W domain s r (fun s => r = (.ok message, s)) fun t s => r = W.call t "pgettext" [context, message] s
def DnpgettextIs (inner : Nat) (domain context msgid1 msgid2 n : V) (s : σ) (r : Py V × σ) : Prop :=
  InDomainIs W domain s r (fun s => GermanicIs W inner msgid1 msgid2 n s r) fun t s => r = W.call t "npgettext" [context, msgid1, msgid2, n] s
end
end PyLean.CoreLibs.GettextMod
