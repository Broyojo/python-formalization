import PyLean.CoreLibs.GettextMod.Spec
import PyLean.CoreLibs.GettextMod.Tape

/-! The rows of the methods and module functions: the outcome, that no other function has it, and wrong functions, run on scripted objects, that do not. -/

namespace PyLean.CoreLibs.GettextMod

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then raise)
open Tape (Val St view world)

/-- A function of up to five objects, in any world, and a statement about one. -/
abbrev Fn := {σ V : Type} → [DecidableEq V] → World σ V → V → V → V → V → V → EM σ V
abbrev Outcome := {σ V : Type} → [DecidableEq V] → World σ V → V → V → V → V → V → σ → Py V × σ → Prop
def Is (P : Outcome) (f : Fn) : Prop := ∀ (σ V : Type) [DecidableEq V] (W : World σ V) (a b c d e : V) (s : σ) r, P W a b c d e s r ↔ r = f W a b c d e s

/-- The run of a function on the scripted objects 0 to 4, `last` in place of the last one that it takes. -/
def run (f : Fn) (tape : List (Except Nat Val)) (e : Val := .obj 4) (d : Val := .obj 3) (b : Val := .obj 1) :=
  view (f world (.obj 0) b (.obj 2) d e { tape })
theorem no {P : Outcome} {f g : Fn} (h : Is P f) (tape : List (Except Nat Val)) (e d b : Val) (ne : run g tape e d b ≠ run f tape e d b) : ¬ Is P g := fun hg =>
  ne (congrArg view ((h _ _ world (.obj 0) b (.obj 2) d e { tape } _).1 ((hg _ _ world (.obj 0) b (.obj 2) d e { tape } _).2 rfl)))

namespace Wrong
section
variable {σ V : Type} [DecidableEq V] (W : World σ V)
/-- The fallback only if there is no result of one's own, or read once, or not at all. -/
def viaOnce (self : V) (name : String) (args : List V) (k : EM σ V) : EM σ V := do
  let f ← W.attr self "_fallback"
  if ← W.truth f then W.call f name args else k
def viaNone (self : V) (name : String) (args : List V) (k : EM σ V) : EM σ V := do
  let f ← W.attr self "_fallback"
  if f ≠ W.none then do let f ← W.attr self "_fallback"; W.call f name args else k
/-- `n` as it is. -/
def plain (a b n : V) : EM σ V := do if ← W.eqOne n then pure a else pure b
/-- The catalog is not asked for the plural form 1. -/
def lookupOnce (self key : V) (name : String) (args : List V) (message : V) : EM σ V := do
  let c ← W.attr self "_catalog"
  match ← W.get c (.one key) with
  | some t => pure t
  | none => viaFallback W self name args (pure message)
/-- The fallback goes first. -/
def lookupLate (self key : V) (name : String) (args : List V) (message : V) : EM σ V :=
  viaFallback W self name args (lookup1 W self key name args message)
/-- Every exception counts as a KeyError; `n` goes through `_as_int2` when there is no form. -/
def lookupAny (self key n : V) (name : String) (args : List V) (a b : V) : EM σ V :=
  lookupN { W with isA := fun _ _ => true } self key n name args a b
def lookupInt (self key n : V) (name : String) (args : List V) (a b : V) : EM σ V :=
  tryElse (do let c ← W.attr self "_catalog"; let p ← W.call self "plural" [n]; W.item c (.pair key p)) (W.isA · "KeyError")
    (viaFallback W self name args (germanic W 1 a b n)) pure
def lookupNoBack (self key n : V) (a b : V) : EM σ V :=
  tryElse (do let c ← W.attr self "_catalog"; let p ← W.call self "plural" [n]; W.item c (.pair key p)) (W.isA · "KeyError") (plain W a b n) pure
end
end Wrong
open Wrong

/-! ### `_as_int` -/

def AsInt2Row : Prop :=
  let P : Outcome := fun W n _ _ _ _ => AsInt2Is W 1 n
  Is P (fun W n _ _ _ _ => asInt2 W 1 n) ∧ (∀ inner, Is (fun W n _ _ _ _ => AsInt2Is W inner n) fun W n _ _ _ _ => asInt2 W inner n) ∧
  -- the TypeError passes; no warning; every exception is taken; a constant stack level
  ¬ Is P (fun W n _ _ _ _ => W.index n) ∧ ¬ Is P (fun W n _ _ _ _ => tryElse (W.index n) (W.isA · "TypeError") (pure n) pure) ∧
  ¬ Is P (fun W n _ _ _ _ => asInt2 { W with isA := fun _ _ => true } 1 n) ∧ ¬ Is P (fun W n _ _ _ _ => asInt2 W 0 n)
theorem asInt2Row_proven : AsInt2Row :=
  have h : ∀ inner, Is (fun W n _ _ _ _ => AsInt2Is W inner n) fun W n _ _ _ _ => asInt2 W inner n := fun i _ _ _ W n _ _ _ _ s r => asInt2_iff W i n s r
  ⟨h 1, h, no (h 1) [.error 0] .none .none .none (by decide +kernel), no (h 1) [.error 0] .none .none .none (by decide +kernel),
    no (h 1) [.error 3] .none .none .none (by decide +kernel), no (h 1) [.error 0] .none .none .none (by decide +kernel)⟩

def AsIntRow : Prop :=
  let P : Outcome := fun W n _ _ _ _ => AsIntIs W 1 n
  Is P (fun W n _ _ _ _ => asInt W 1 n) ∧
  -- no `round`; its TypeError passes; every exception of it becomes a TypeError
  ¬ Is P (fun W n _ _ _ _ => asInt2 W 2 n) ∧ ¬ Is P (fun W n _ _ _ _ => do W.round n; asInt2 W 2 n) ∧
  ¬ Is P (fun W n _ _ _ _ => tryElse (W.round n) (fun _ => true) (do let c ← W.className n; raise (.typeError (pluralMsg c))) fun _ => asInt2 W 2 n)
theorem asIntRow_proven : AsIntRow :=
  have h : Is (fun W n _ _ _ _ => AsIntIs W 1 n) fun W n _ _ _ _ => asInt W 1 n := fun _ _ _ W n _ _ _ _ s r => asInt_iff W 1 n s r
  ⟨h, no h [.error 0] .none .none .none (by decide +kernel), no h [.error 0] .none .none .none (by decide +kernel),
    no h [.error 3] .none .none .none (by decide +kernel)⟩

/-! ### `NullTranslations` -/

def NullInitRow : Prop :=
  let P : Outcome := fun W self d fp _ _ => NullInitIs W d self fp
  Is P (fun W self d fp _ _ => nullInit W d self fp) ∧
  -- `_parse` never called; called before the attributes are there too; called for None too
  ¬ Is P (fun W self d _ _ _ => nullInit W d self W.none) ∧
  ¬ Is P (fun W self d fp _ _ => do let _ ← W.call self "_parse" [fp]; nullInit W d self fp) ∧
  ¬ Is P (fun W self d fp _ _ => do let _ ← nullInit W d self W.none; let _ ← W.call self "_parse" [fp]; pure W.none)
theorem nullInitRow_proven : NullInitRow := by
  have h : Is (fun W self d fp _ _ => NullInitIs W d self fp) (fun W self d fp _ _ => nullInit W d self fp) := fun _ _ _ W a b c _ _ s r => nullInit_iff W b a c s r
  refine ⟨h, no h [] .none .none .none (by decide +kernel), no h [] .none .none .none (by decide +kernel), fun hg => ?_⟩
  have := (h _ _ world (.obj 0) .none .none .none .none { tape := [] } _).1 ((hg _ _ world (.obj 0) .none .none .none .none { tape := [] } _).2 rfl)
  exact absurd (congrArg view this) (by decide +kernel)

def NullAddRow : Prop :=
  let P : Outcome := fun W self f _ _ _ => NullAddIs W self f
  Is P (fun W self f _ _ _ => nullAdd W self f) ∧
  -- the fallback replaced; put in front; one that is there kept, and the new one lost
  ¬ Is P (fun W self f _ _ _ => do W.setattr self "_fallback" f; pure W.none) ∧
  ¬ Is P (fun W self f _ _ _ => do let g ← W.attr self "_fallback"; let _ ← W.call f "add_fallback" [g]; W.setattr self "_fallback" f; pure W.none) ∧
  ¬ Is P (fun W self f _ _ _ => do let g ← W.attr self "_fallback"; if ← W.truth g then pure W.none else do W.setattr self "_fallback" f; pure W.none)
theorem nullAddRow_proven : NullAddRow :=
  have h : Is (fun W self f _ _ _ => NullAddIs W self f) (fun W self f _ _ _ => nullAdd W self f) := fun _ _ _ W a b _ _ _ s r => nullAdd_iff W a b s r
  ⟨h, no h [.ok (.obj 7)] .none .none .none (by decide +kernel), no h [.ok (.obj 7)] .none .none .none (by decide +kernel),
    no h [.ok (.obj 7)] .none .none .none (by decide +kernel)⟩

def NullGettextRow : Prop :=
  let P : Outcome := fun W self m _ _ _ => NullGettextIs W self m
  Is P (fun W self m _ _ _ => nullGettext W self m) ∧ ¬ Is P (fun _ _ m _ _ _ => pure m) ∧
  ¬ Is P (fun W self m _ _ _ => viaOnce W self "gettext" [m] (pure m)) ∧ ¬ Is P (fun W self m _ _ _ => viaNone W self "gettext" [m] (pure m)) ∧
  ¬ Is P (fun W self m _ _ _ => viaFallback W self "gettext" [m] (pure W.none))
theorem nullGettextRow_proven : NullGettextRow :=
  have h : Is (fun W self m _ _ _ => NullGettextIs W self m) (fun W self m _ _ _ => nullGettext W self m) := fun _ _ _ W _ _ _ _ _ _ _ => via_iff W fun _ => Iff.rfl
  ⟨h, no h [] .none .none (.str "m") (by decide +kernel), no h [.ok (.obj 7)] .none .none (.str "m") (by decide +kernel),
    no h [.ok (.int 0)] .none .none (.str "m") (by decide +kernel), no h [] .none .none (.str "m") (by decide +kernel)⟩

def NullPgettextRow : Prop :=
  let P : Outcome := fun W self c m _ _ => NullPgettextIs W self c m
  Is P (fun W self c m _ _ => nullPgettext W self c m) ∧ ¬ Is P (fun _ _ _ m _ _ => pure m) ∧
  ¬ Is P (fun W self c m _ _ => viaFallback W self "gettext" [m] (pure m)) ∧ ¬ Is P (fun W self c m _ _ => viaNone W self "pgettext" [c, m] (pure m)) ∧
  ¬ Is P (fun W self c m _ _ => viaFallback W self "pgettext" [m, c] (pure m)) ∧ ¬ Is P (fun W self c m _ _ => viaFallback W self "pgettext" [c, m] (pure c))
theorem nullPgettextRow_proven : NullPgettextRow :=
  have h : Is (fun W self c m _ _ => NullPgettextIs W self c m) (fun W self c m _ _ => nullPgettext W self c m) := fun _ _ _ W _ _ _ _ _ _ _ => via_iff W fun _ => Iff.rfl
  ⟨h, no h [] .none .none .none (by decide +kernel), no h [.ok (.obj 7)] .none .none .none (by decide +kernel),
    no h [.ok (.int 0)] .none .none .none (by decide +kernel), no h [.ok (.obj 7), .ok .none, .ok (.obj 7)] .none .none .none (by decide +kernel),
    no h [] .none .none .none (by decide +kernel)⟩

def NullNgettextRow : Prop :=
  let P : Outcome := fun W self a b n _ => NullNgettextIs W self a b n
  Is P (fun W self a b n _ => nullNgettext W self a b n) ∧
  -- the forms exchanged; `n` not made an int; `n` made an int before the fallback gets it; no fallback
  ¬ Is P (fun W self a b n _ => viaFallback W self "ngettext" [a, b, n] (germanic W 1 b a n)) ∧
  ¬ Is P (fun W self a b n _ => viaFallback W self "ngettext" [a, b, n] (plain W a b n)) ∧
  ¬ Is P (fun W self a b n _ => do let n ← asInt2 W 1 n; viaFallback W self "ngettext" [a, b, n] (plain W a b n)) ∧
  ¬ Is P (fun W _ a b n _ => germanic W 1 a b n)
theorem nullNgettextRow_proven : NullNgettextRow :=
  have h : Is (fun W self a b n _ => NullNgettextIs W self a b n) (fun W self a b n _ => nullNgettext W self a b n) :=
    fun _ _ _ W _ _ _ _ _ _ _ => via_iff W fun _ => germanic_iff W _ _ _ _ _ _
  ⟨h, no h [] .none (.int 1) .none (by decide +kernel), no h [] .none (.obj 3) .none (by decide +kernel), no h [] .none (.obj 3) .none (by decide +kernel),
    no h [.ok (.obj 7)] .none (.int 1) .none (by decide +kernel)⟩

def NullNpgettextRow : Prop :=
  let P : Outcome := fun W self c a b n => NullNpgettextIs W self c a b n
  Is P (fun W self c a b n => nullNpgettext W self c a b n) ∧
  -- the context is lost; the forms exchanged; `n` not made an int; no fallback
  ¬ Is P (fun W self _ a b n => nullNgettext W self a b n) ∧
  ¬ Is P (fun W self c a b n => viaFallback W self "npgettext" [c, a, b, n] (germanic W 1 b a n)) ∧
  ¬ Is P (fun W self c a b n => viaFallback W self "npgettext" [c, a, b, n] (plain W a b n)) ∧ ¬ Is P (fun W _ _ a b n => germanic W 1 a b n)
theorem nullNpgettextRow_proven : NullNpgettextRow :=
  have h : Is (fun W self c a b n => NullNpgettextIs W self c a b n) (fun W self c a b n => nullNpgettext W self c a b n) :=
    fun _ _ _ W _ _ _ _ _ _ _ => via_iff W fun _ => germanic_iff W _ _ _ _ _ _
  ⟨h, no h [.ok (.obj 7)] (.int 1) .none .none (by decide +kernel), no h [] (.int 1) .none .none (by decide +kernel), no h [] (.obj 4) .none .none (by decide +kernel),
    no h [.ok (.obj 7)] (.int 1) .none .none (by decide +kernel)⟩

def NullInstallRow : Prop :=
  let P : Outcome := fun W self names _ _ _ => NullInstallIs W self names
  Is P (fun W self names _ _ _ => nullInstall W self names) ∧
  -- the names ignored; every name taken; the four whatever is asked for
  ¬ Is P (fun W self _ _ _ _ => nullInstall W self W.none) ∧
  ¬ Is P (fun W self names _ _ _ => do let f ← W.attr self "gettext"; W.setBuiltin "_" f; let l ← W.setOf names; installAll W self l) ∧
  ¬ Is P (fun W self names _ _ _ => do let f ← W.attr self "gettext"; W.setBuiltin "_" f; let _ ← W.setOf names; installAll W self (W.order allowed))
theorem nullInstallRow_proven : NullInstallRow :=
  have h : Is (fun W self names _ _ _ => NullInstallIs W self names) (fun W self names _ _ _ => nullInstall W self names) := fun _ _ _ W a b _ _ _ s r => nullInstall_iff W a b s r
  ⟨h, no h [.ok .none, .ok .none, .ok (.int 2)] .none .none (.obj 1) (by decide +kernel),
    no h [.ok .none, .ok .none, .ok (.int 16)] .none .none (.obj 1) (by decide +kernel), no h [.ok .none, .ok .none, .ok (.int 16)] .none .none (.obj 1) (by decide +kernel)⟩

/-! ### `GNUTranslations` -/

def GnuGettextRow : Prop :=
  let P : Outcome := fun W self m _ _ _ => GnuGettextIs W self m
  Is P (fun W self m _ _ _ => gnuGettext W self m) ∧ ¬ Is P (fun W self m _ _ _ => nullGettext W self m) ∧
  ¬ Is P (fun W self m _ _ _ => lookupOnce W self m "gettext" [m] m) ∧ ¬ Is P (fun W self m _ _ _ => lookupLate W self m "gettext" [m] m) ∧
  ¬ Is P (fun W self m _ _ _ => lookup1 W self m "gettext" [m] W.none)
theorem gnuGettextRow_proven : GnuGettextRow :=
  have h : Is (fun W self m _ _ _ => GnuGettextIs W self m) (fun W self m _ _ _ => gnuGettext W self m) := fun _ _ _ W _ _ _ _ _ _ _ => lookup1_iff W _ _ _ _ _ _ _
  ⟨h, no h [] .none .none (.str "m") (by decide +kernel), no h [] .none .none (.str "m") (by decide +kernel), no h [] .none .none (.str "m") (by decide +kernel),
    no h [] .none .none (.str "m") (by decide +kernel)⟩

def GnuPgettextRow : Prop :=
  let P : Outcome := fun W self c m _ _ => GnuPgettextIs W self c m
  Is P (fun W self c m _ _ => gnuPgettext W self c m) ∧
  -- the context ignored; the two exchanged in the key; the fallback gets the key; the key is the result
  ¬ Is P (fun W self _ m _ _ => gnuGettext W self m) ∧
  ¬ Is P (fun W self c m _ _ => do let f ← W.attr self "CONTEXT"; let k ← W.format f m c; lookup1 W self k "pgettext" [c, m] m) ∧
  ¬ Is P (fun W self c m _ _ => do let f ← W.attr self "CONTEXT"; let k ← W.format f c m; lookup1 W self k "gettext" [k] m) ∧
  ¬ Is P (fun W self c m _ _ => do let f ← W.attr self "CONTEXT"; let k ← W.format f c m; lookup1 W self k "pgettext" [c, m] k)
theorem gnuPgettextRow_proven : GnuPgettextRow :=
  have h : Is (fun W self c m _ _ => GnuPgettextIs W self c m) (fun W self c m _ _ => gnuPgettext W self c m) :=
    fun _ _ _ W _ _ _ _ _ _ _ => then_iff fun _ _ => then_iff fun _ _ => lookup1_iff W _ _ _ _ _ _ _
  ⟨h, no h [] .none .none .none (by decide +kernel), no h [] .none .none .none (by decide +kernel),
    no h [.ok .none, .ok (.str "k"), .ok .none, .ok .none, .ok .none, .ok .none, .ok .none, .ok (.obj 7)] .none .none .none (by decide +kernel),
    no h [.ok .none, .ok (.str "k")] .none .none .none (by decide +kernel)⟩

def GnuNgettextRow : Prop :=
  let P : Outcome := fun W self a b n _ => GnuNgettextIs W self a b n
  Is P (fun W self a b n _ => gnuNgettext W self a b n) ∧
  -- the plural message is the key; every exception is a miss; `n` made an int for the default; no fallback
  ¬ Is P (fun W self a b n _ => lookupN W self b n "ngettext" [a, b, n] a b) ∧ ¬ Is P (fun W self a b n _ => lookupAny W self a n "ngettext" [a, b, n] a b) ∧
  ¬ Is P (fun W self a b n _ => lookupInt W self a n "ngettext" [a, b, n] a b) ∧ ¬ Is P (fun W self a b n _ => lookupNoBack W self a n a b)
theorem gnuNgettextRow_proven : GnuNgettextRow :=
  have h : Is (fun W self a b n _ => GnuNgettextIs W self a b n) (fun W self a b n _ => gnuNgettext W self a b n) := fun _ _ _ W _ _ _ _ _ _ _ => lookupN_iff W _ _ _ _ _ _ _ _ _
  ⟨h, no h [] .none (.int 1) (.obj 1) (by decide +kernel), no h [.ok .none, .ok .none, .error 3] .none (.int 1) .none (by decide +kernel),
    no h [.ok .none, .ok .none, .error 1] .none (.obj 3) .none (by decide +kernel),
    no h [.ok .none, .ok .none, .error 1, .ok (.obj 7)] .none (.int 1) .none (by decide +kernel)⟩

def GnuNpgettextRow : Prop :=
  let P : Outcome := fun W self c a b n => GnuNpgettextIs W self c a b n
  let key {σ V : Type} [DecidableEq V] (W : World σ V) (self c a : V) (k : V → EM σ V) : EM σ V := do
    let f ← W.attr self "CONTEXT"; let i ← W.format f c a; k i
  Is P (fun W self c a b n => gnuNpgettext W self c a b n) ∧
  -- the context ignored; every exception is a miss; `n` made an int for the default; no fallback
  ¬ Is P (fun W self _ a b n => gnuNgettext W self a b n) ∧ ¬ Is P (fun W self c a b n => key W self c a fun i => lookupAny W self i n "npgettext" [c, a, b, n] a b) ∧
  ¬ Is P (fun W self c a b n => key W self c a fun i => lookupInt W self i n "npgettext" [c, a, b, n] a b) ∧
  ¬ Is P (fun W self c a b n => key W self c a fun i => lookupNoBack W self i n a b)
theorem gnuNpgettextRow_proven : GnuNpgettextRow :=
  have h : Is (fun W self c a b n => GnuNpgettextIs W self c a b n) (fun W self c a b n => gnuNpgettext W self c a b n) :=
    fun _ _ _ W _ _ _ _ _ _ _ => then_iff fun _ _ => then_iff fun _ _ => lookupN_iff W _ _ _ _ _ _ _ _ _
  ⟨h, no h [] (.int 1) .none .none (by decide +kernel), no h [.ok .none, .ok .none, .ok .none, .ok .none, .error 3] (.int 1) .none .none (by decide +kernel),
    no h [.ok .none, .ok .none, .ok .none, .ok .none, .error 1] (.obj 4) .none .none (by decide +kernel),
    no h [.ok .none, .ok .none, .ok .none, .ok .none, .error 1, .ok (.obj 7)] (.int 1) .none .none (by decide +kernel)⟩

/-! ### The module functions -/

def InstallRow : Prop :=
  let P : Outcome := fun W d l n _ _ => ModInstallIs W d l n
  Is P (fun W d l n _ _ => modInstall W d l n) ∧
  -- without `fallback=True`; the names lost; the directory lost
  ¬ Is P (fun W d l n _ _ => do let t ← W.translation d l false; let _ ← W.call t "install" [n]; pure W.none) ∧
  ¬ Is P (fun W d l _ _ _ => modInstall W d l W.none) ∧ ¬ Is P (fun W d _ n _ _ => modInstall W d W.none n)
theorem installRow_proven : InstallRow :=
  have h : Is (fun W d l n _ _ => ModInstallIs W d l n) (fun W d l n _ _ => modInstall W d l n) := fun _ _ _ W _ _ _ _ _ _ _ => then_iff fun _ _ => then_iff fun _ _ => Iff.rfl
  ⟨h, no h [] .none .none (.obj 1) (by decide +kernel), no h [] .none .none (.obj 1) (by decide +kernel), no h [] .none .none (.obj 1) (by decide +kernel)⟩

def TextdomainRow : Prop :=
  let P : Outcome := fun W d _ _ _ _ => TextdomainIs W d
  Is P (fun W d _ _ _ _ => textdomain W d) ∧
  -- never sets; gives the domain before; sets None too
  ¬ Is P (fun W _ _ _ _ _ => getS W.domain) ∧ ¬ Is P (fun W d _ _ _ _ s => (.ok (W.domain s), (textdomain W d s).2)) ∧
  ¬ Is P (fun W d _ _ _ _ s => (.ok d, W.setDomain d s))
theorem textdomainRow_proven : TextdomainRow := by
  have h : Is (fun W d _ _ _ _ => TextdomainIs W d) (fun W d _ _ _ _ => textdomain W d) := fun _ _ _ W d _ _ _ _ s r => textdomain_iff W d s r
  refine ⟨h, no h [] .none .none .none (by decide +kernel), no h [] .none .none .none (by decide +kernel), fun hg => ?_⟩
  have := (h _ _ world .none .none .none .none .none { tape := [] } _).1 ((hg _ _ world .none .none .none .none .none { tape := [] } _).2 rfl)
  exact absurd (congrArg view this) (by decide +kernel)

def BindRow : Prop :=
  let P : Outcome := fun W d l _ _ _ => BindIs W d l
  Is P (fun W d l _ _ _ => bindtextdomain W d l) ∧
  -- never binds; binds None too; None instead of the default directory
  ¬ Is P (fun W d _ _ _ _ => bindtextdomain W d W.none) ∧ ¬ Is P (fun W d l _ _ _ => do W.dirSet d l; let e ← getS W.defaultDir; W.dirGet d e) ∧
  ¬ Is P (fun W d l _ _ _ => do let _ ← bindtextdomain W d l; W.dirGet d W.none)
theorem bindRow_proven : BindRow :=
  have h : Is (fun W d l _ _ _ => BindIs W d l) (fun W d l _ _ _ => bindtextdomain W d l) := fun _ _ _ W d l _ _ _ s r => bind_iff W d l s r
  ⟨h, no h [] .none .none (.obj 1) (by decide +kernel), no h [] .none .none .none (by decide +kernel), no h [] .none .none .none (by decide +kernel)⟩

/-- The wrong ways to look for a domain: no directory bound to it; any exception is a miss; an exception of the method is a miss too. -/
def anyDir {σ V : Type} (W : World σ V) (d : V) (h : EM σ V) (k : V → EM σ V) : EM σ V := tryElse (W.translation d W.none false) (W.isA · "OSError") h k
def anyExc {σ V : Type} (W : World σ V) (d : V) (h : EM σ V) (k : V → EM σ V) : EM σ V := inDomain { W with isA := fun _ _ => true } d h k
def wideTry {σ V : Type} (W : World σ V) (d : V) (h : EM σ V) (k : V → EM σ V) : EM σ V :=
  tryElse (do let l ← W.dirGet d W.none; let t ← W.translation d l false; k t) (W.isA · "OSError") h pure

def DgettextRow : Prop :=
  let P : Outcome := fun W d m _ _ _ => DgettextIs W d m
  Is P (fun W d m _ _ _ => dgettext W d m) ∧ ¬ Is P (fun W d m _ _ _ => anyDir W d (pure m) fun t => W.call t "gettext" [m]) ∧
  ¬ Is P (fun W d m _ _ _ => anyExc W d (pure m) fun t => W.call t "gettext" [m]) ∧ ¬ Is P (fun W d m _ _ _ => wideTry W d (pure m) fun t => W.call t "gettext" [m])
theorem dgettextRow_proven : DgettextRow :=
  have h : Is (fun W d m _ _ _ => DgettextIs W d m) (fun W d m _ _ _ => dgettext W d m) := fun _ _ _ W _ _ _ _ _ _ _ => inDomain_iff W (fun _ => Iff.rfl) fun _ _ => Iff.rfl
  ⟨h, no h [] .none .none .none (by decide +kernel), no h [.error 3] .none .none .none (by decide +kernel), no h [.ok .none, .ok .none, .error 2] .none .none .none (by decide +kernel)⟩
def DpgettextRow : Prop :=
  let P : Outcome := fun W d c m _ _ => DpgettextIs W d c m
  Is P (fun W d c m _ _ => dpgettext W d c m) ∧ ¬ Is P (fun W d _ m _ _ => dgettext W d m) ∧ ¬ Is P (fun W d c m _ _ => inDomain W d (pure c) fun t => W.call t "pgettext" [c, m]) ∧
  ¬ Is P (fun W d c m _ _ => anyExc W d (pure m) fun t => W.call t "pgettext" [c, m]) ∧ ¬ Is P (fun W d c m _ _ => wideTry W d (pure m) fun t => W.call t "pgettext" [c, m])
theorem dpgettextRow_proven : DpgettextRow :=
  have h : Is (fun W d c m _ _ => DpgettextIs W d c m) (fun W d c m _ _ => dpgettext W d c m) := fun _ _ _ W _ _ _ _ _ _ _ => inDomain_iff W (fun _ => Iff.rfl) fun _ _ => Iff.rfl
  ⟨h, no h [] .none .none .none (by decide +kernel), no h [.error 2] .none .none .none (by decide +kernel), no h [.error 3] .none .none .none (by decide +kernel),
    no h [.ok .none, .ok .none, .error 2] .none .none .none (by decide +kernel)⟩
def DngettextRow : Prop :=
  let P : Outcome := fun W d a b n _ => DngettextIs W 1 d a b n
  Is P (fun W d a b n _ => dngettext W 1 d a b n) ∧ ¬ Is P (fun W d a b n _ => inDomain W d (germanic W 1 b a n) fun t => W.call t "ngettext" [a, b, n]) ∧
  ¬ Is P (fun W d a b n _ => inDomain W d (plain W a b n) fun t => W.call t "ngettext" [a, b, n]) ∧
  ¬ Is P (fun W d a b n _ => wideTry W d (germanic W 1 a b n) fun t => W.call t "ngettext" [a, b, n])
theorem dngettextRow_proven : DngettextRow :=
  have h : Is (fun W d a b n _ => DngettextIs W 1 d a b n) (fun W d a b n _ => dngettext W 1 d a b n) :=
    fun _ _ _ W _ _ _ _ _ _ _ => inDomain_iff W (fun _ => germanic_iff W _ _ _ _ _ _) fun _ _ => Iff.rfl
  ⟨h, no h [.error 2] .none (.int 1) .none (by decide +kernel), no h [.error 2] .none (.obj 3) .none (by decide +kernel),
    no h [.ok .none, .ok .none, .error 2] .none (.int 1) .none (by decide +kernel)⟩
def DnpgettextRow : Prop :=
  let P : Outcome := fun W d c a b n => DnpgettextIs W 1 d c a b n
  Is P (fun W d c a b n => dnpgettext W 1 d c a b n) ∧ ¬ Is P (fun W d _ a b n => dngettext W 1 d a b n) ∧
  ¬ Is P (fun W d c a b n => inDomain W d (germanic W 1 b a n) fun t => W.call t "npgettext" [c, a, b, n]) ∧
  ¬ Is P (fun W d c a b n => inDomain W d (plain W a b n) fun t => W.call t "npgettext" [c, a, b, n]) ∧
  ¬ Is P (fun W d c a b n => wideTry W d (germanic W 1 a b n) fun t => W.call t "npgettext" [c, a, b, n])
theorem dnpgettextRow_proven : DnpgettextRow :=
  have h : Is (fun W d c a b n => DnpgettextIs W 1 d c a b n) (fun W d c a b n => dnpgettext W 1 d c a b n) :=
    fun _ _ _ W _ _ _ _ _ _ _ => inDomain_iff W (fun _ => germanic_iff W _ _ _ _ _ _) fun _ _ => Iff.rfl
  ⟨h, no h [] .none .none .none (by decide +kernel), no h [.error 2] (.int 1) .none .none (by decide +kernel), no h [.error 2] (.obj 4) .none .none (by decide +kernel),
    no h [.ok .none, .ok .none, .error 2] (.int 1) .none .none (by decide +kernel)⟩

/-- The four functions of the current domain: those of `_current_domain` as it is at the call. The stack level of a warning counts one frame more. -/
def GettextRow : Prop :=
  let P : Outcome := fun W m _ _ _ _ s => DgettextIs W (W.domain s) m s
  Is P (fun W m _ _ _ _ => gettext W m) ∧ ¬ Is P (fun W m _ _ _ _ => dgettext W W.none m) ∧ ¬ Is P (fun _ m _ _ _ _ => pure m) ∧ ¬ Is P (fun W m _ _ _ _ s => dgettext W m (W.domain s) s)
theorem gettextRow_proven : GettextRow :=
  have h : Is (fun W m _ _ _ _ s => DgettextIs W (W.domain s) m s) (fun W m _ _ _ _ => gettext W m) := fun _ _ _ W _ _ _ _ _ _ _ => inDomain_iff W (fun _ => Iff.rfl) fun _ _ => Iff.rfl
  ⟨h, no h [] .none .none .none (by decide +kernel), no h [] .none .none .none (by decide +kernel), no h [] .none .none .none (by decide +kernel)⟩
def PgettextRow : Prop :=
  let P : Outcome := fun W c m _ _ _ s => DpgettextIs W (W.domain s) c m s
  Is P (fun W c m _ _ _ => pgettext W c m) ∧ ¬ Is P (fun W _ m _ _ _ => gettext W m) ∧ ¬ Is P (fun W c m _ _ _ => dpgettext W W.none c m) ∧ ¬ Is P (fun W c m _ _ _ => pgettext W m c)
theorem pgettextRow_proven : PgettextRow :=
  have h : Is (fun W c m _ _ _ s => DpgettextIs W (W.domain s) c m s) (fun W c m _ _ _ => pgettext W c m) := fun _ _ _ W _ _ _ _ _ _ _ => inDomain_iff W (fun _ => Iff.rfl) fun _ _ => Iff.rfl
  ⟨h, no h [] .none .none .none (by decide +kernel), no h [] .none .none .none (by decide +kernel), no h [] .none .none .none (by decide +kernel)⟩
def NgettextRow : Prop :=
  let P : Outcome := fun W a b n _ _ s => DngettextIs W 2 (W.domain s) a b n s
  Is P (fun W a b n _ _ => ngettext W a b n) ∧ ¬ Is P (fun W a b n _ _ => ngettext W b a n) ∧ ¬ Is P (fun W a b n _ _ => dngettext W 2 W.none a b n) ∧
  ¬ Is P (fun W a b n _ _ => germanic W 2 a b n)
theorem ngettextRow_proven : NgettextRow :=
  have h : Is (fun W a b n _ _ s => DngettextIs W 2 (W.domain s) a b n s) (fun W a b n _ _ => ngettext W a b n) :=
    fun _ _ _ W _ _ _ _ _ _ _ => inDomain_iff W (fun _ => germanic_iff W _ _ _ _ _ _) fun _ _ => Iff.rfl
  ⟨h, no h [] .none .none .none (by decide +kernel), no h [] .none .none .none (by decide +kernel), no h [] .none .none .none (by decide +kernel)⟩
def NpgettextRow : Prop :=
  let P : Outcome := fun W c a b n _ s => DnpgettextIs W 2 (W.domain s) c a b n s
  Is P (fun W c a b n _ => npgettext W c a b n) ∧ ¬ Is P (fun W _ a b n _ => ngettext W a b n) ∧ ¬ Is P (fun W c a b n _ => npgettext W c b a n) ∧
  ¬ Is P (fun W c a b n _ => dnpgettext W 2 W.none c a b n)
theorem npgettextRow_proven : NpgettextRow :=
  have h : Is (fun W c a b n _ s => DnpgettextIs W 2 (W.domain s) c a b n s) (fun W c a b n _ => npgettext W c a b n) :=
    fun _ _ _ W _ _ _ _ _ _ _ => inDomain_iff W (fun _ => germanic_iff W _ _ _ _ _ _) fun _ _ => Iff.rfl
  ⟨h, no h [] .none .none .none (by decide +kernel), no h [] .none .none .none (by decide +kernel), no h [] .none .none .none (by decide +kernel)⟩

end PyLean.CoreLibs.GettextMod
