import PyLean.CoreLibs.LineMod.Laws
import PyLean.CoreLibs.LineMod.Tape

/-! The rows of Lib/linecache.py: the outcome, that no other function has it, and wrong functions, run in the scripted world, that do not. -/

namespace PyLean.CoreLibs.LineMod

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.GettextMod (Str cs tryElse)
open PyLean.CoreLibs.GettextMod.Mo (put)
open PyLean.CoreLibs.Functools.Eff (EM Then raise)
open Tape (TS M Val world view)

/-- All arguments that a function here can have. -/
structure Args (V C : Type) where
  f : Str := []
  g : Globals V := .none
  d : List (String × V) := []
  v : V
  c : C
  lineno : Int := 1
  name : Option Str := none
  text : Str := []
  n : Nat := 9
abbrev Fn (A : Type → Type → Type) := {ω V T F C : Type} → Ops ω V T F C → Args V C → EM (Mod ω V T) (A V T)
abbrev Outcome (A : Type → Type → Type) := {ω V T F C : Type} → Ops ω V T F C → Args V C → Mod ω V T → Py (A V T) × Mod ω V T → Prop
def Is {A : Type → Type → Type} (P : Outcome A) (f : Fn A) : Prop :=
  ∀ (ω V T F C : Type) (O : Ops ω V T F C) (x : Args V C) (s : Mod ω V T) (r : Py (A V T) × Mod ω V T), P O x s r ↔ r = f O x s
abbrev X := Args Val Val
theorem no {A : Type → Type → Type} {B : Type} (sh : A Val Nat → B) {P : Outcome A} {f g : Fn A} (h : Is P f) (x : X) (s : M)
    (ne : view sh (g world x s) ≠ view sh (f world x s)) : ¬ Is P g := fun hg =>
  ne (congrArg (view sh) ((h _ _ _ _ _ world x s _).1 ((hg _ _ _ _ _ world x s _).2 rfl)))
abbrev Lines : Type → Type → Type := fun _ _ => List Str
abbrev Line : Type → Type → Type := fun _ _ => Str
abbrev Nothing : Type → Type → Type := fun _ _ => Unit

def file (t : Nat) (l : String) (name : String) : Entry Val Nat := .full 1 (some t) [cs l] (.str (cs name))
def mod (t : TS := {}) (cache : List (Str × Entry Val Nat) := []) (inter : List (Key × Entry Val Nat) := []) : M := { cache, inter, ext := t }
def x0 : X := { v := .none, c := .code (cs "f") (cs "q") 1 [] }
def xa : X := { x0 with f := cs "/a" }

/-! ### `_source_unavailable`, `clearcache` -/

def IsUnavailable (g : Str → Bool) : Prop := ∀ (f : Str) (b : Bool),
  ((f = [] ∨ (f.head? = some 60 ∧ f.getLast? = some 62 ∧ ¬ cs "<frozen " <+: f) → b = true) ∧
   (¬ (f = [] ∨ (f.head? = some 60 ∧ f.getLast? = some 62 ∧ ¬ cs "<frozen " <+: f)) → b = false)) ↔ b = g f
def UnavailableRow : Prop := IsUnavailable unavailable ∧ ¬ IsUnavailable (fun f => f = [] || (f.head? = some 60 && f.getLast? = some 62)) ∧
  ¬ IsUnavailable (fun f => f.head? = some 60 && f.getLast? = some 62 && !(cs "<frozen ").isPrefixOf f) ∧
  ¬ IsUnavailable (fun f => f = [] || (f.head? = some 60 && !(cs "<frozen ").isPrefixOf f))
theorem unavailableRow_proven : UnavailableRow := by
  have h : IsUnavailable unavailable := by
    intro f b
    have e := unavailable_iff f
    unfold Between at e
    rw [and_assoc] at e
    rw [← e]
    cases b <;> cases unavailable f <;> simp
  have bad : ∀ (g : Str → Bool) (f : Str), g f ≠ unavailable f → ¬ IsUnavailable g := fun g f ne hg => ne ((h f _).1 ((hg f _).2 rfl))
  exact ⟨h, bad _ (cs "<frozen a>") (by decide +kernel), bad _ [] (by decide +kernel), bad _ (cs "<a") (by decide +kernel)⟩

/-! ### The loader -/

def BlessRow : Prop :=
  let P : Outcome fun V _ => V := fun O x => BlessIs O x.d
  Is P (fun O x => bless O x.d) ∧
  -- the loader of the spec without a look at the other; no warning; the spec's after the warning; `__main__` not known
  ¬ Is P (fun O x => O.attr ((x.d.lookup "__spec__").getD O.none) "loader") ∧
  ¬ Is P (fun O x => bless { O with warn := fun _ => pure () } x.d) ∧
  ¬ Is P (fun O x => do
    let l ← bless O x.d
    if O.isNone l then pure l else let own ← O.attr ((x.d.lookup "__spec__").getD O.none) "loader"; pure (if O.isNone own then l else own)) ∧
  ¬ Is P (fun O x => bless { O with isMain := fun _ => pure false } x.d)
theorem blessRow_proven : BlessRow := by
  have h : Is (A := fun V _ => V) (fun O x => BlessIs O x.d) (fun O x => bless O x.d) := fun _ _ _ _ _ O x s r => bless_iff O x.d s r
  exact ⟨h, no Val.show h { x0 with d := [("__loader__", .obj 1)] } (mod) (by decide +kernel),
    no Val.show h { x0 with d := [("__loader__", .obj 1)] } (mod) (by decide +kernel),
    no Val.show h { x0 with d := [("__loader__", .obj 1), ("__spec__", .obj 2)] } (mod { obj := [(0, .ok (.obj 3)), (0, .ok (.obj 3))] }) (by decide +kernel),
    no Val.show h { x0 with d := [("__loader__", .obj 1), ("__name__", .str (cs "__main__"))] } (mod) (by decide +kernel)⟩
def MakeLazyRow : Prop :=
  let P : Outcome fun V _ => Option (V × V) := fun O x => MakeLazyIs O x.f x.g
  Is P (fun O x => makeLazy O x.f x.g) ∧
  -- `__name__` always; the `__loader__` without a check; other objects as no globals; `<frozen ...>` too
  ¬ Is P (fun O x => makeLazy { O with truth := fun _ => pure false } x.f x.g) ∧
  ¬ Is P (fun O x => makeLazy { O with truth := fun _ => pure true } x.f x.g) ∧
  ¬ Is P (fun O x => match x.g with | .other _ => pure none | g => makeLazy O x.f g) ∧
  ¬ Is P (fun O x => makeLazy O (if (cs "<frozen ").isPrefixOf x.f then cs "f" else x.f) x.g)
def showLazy (p : Option (Val × Val)) : Option (String × String) := p.map fun (a, b) => (a.show, b.show)
def globals : Globals Val := .dict [("__name__", .str (cs "m")), ("__spec__", .obj 1), ("__loader__", .obj 2)]
theorem makeLazyRow_proven : MakeLazyRow := by
  have h : Is (A := fun V _ => Option (V × V)) (fun O x => MakeLazyIs O x.f x.g) (fun O x => makeLazy O x.f x.g) := fun _ _ _ _ _ O x s r => makeLazy_iff O _ _ s r
  exact ⟨h, no showLazy h { xa with g := globals } (mod { obj := [(0, .ok (.str (cs "s"))), (0, .ok (.obj 2)), (0, .ok (.obj 3))], flag := [(0, .ok false)] }) (by decide +kernel),
    no showLazy h { xa with g := globals } (mod { obj := [(0, .ok .none), (0, .ok (.obj 2)), (0, .ok (.obj 3))], flag := [(0, .ok false)] }) (by decide +kernel),
    no showLazy h { xa with g := .other "int" } (mod) (by decide +kernel), no showLazy h { x0 with f := cs "<frozen a>", g := globals } (mod) (by decide +kernel)⟩
def LazycacheRow : Prop :=
  let P : Outcome fun _ _ => Bool := fun O x => LazycacheIs O x.f x.g
  Is P (fun O x => lazycache O x.f x.g) ∧
  -- an entry is replaced; True for every entry; nothing stored
  ¬ Is P (fun O x => do let _ ← pop x.f; lazycache O x.f x.g) ∧
  ¬ Is P (fun O x => do match ← get x.f with | some _ => pure true | none => lazycache O x.f x.g) ∧
  ¬ Is P (fun O x => do match ← get x.f with | some _ => lazycache O x.f x.g | none => pure (← makeLazy O x.f x.g).isSome)
theorem lazycacheRow_proven : LazycacheRow := by
  have h : Is (A := fun _ _ => Bool) (fun O x => LazycacheIs O x.f x.g) (fun O x => lazycache O x.f x.g) := fun _ _ _ _ _ O x s r => lazycache_iff O _ _ s r
  exact ⟨h, no id h xa (mod {} [(cs "/a", file 1 "x\n" "/a")]) (by decide +kernel), no id h xa (mod {} [(cs "/a", file 1 "x\n" "/a")]) (by decide +kernel),
    no id h { xa with g := globals } (mod { obj := [(0, .ok (.str (cs "s"))), (0, .ok (.obj 2)), (0, .ok (.obj 3))], flag := [(0, .ok false)] }) (by decide +kernel)⟩

/-! ### Reading -/

def ArchiveRow : Prop :=
  let P : Outcome fun _ _ => Option Str := fun O x => ArchiveIs O x.n x.v
  Is P (fun O x => archive O x.n x.v) ∧
  -- the file itself as an archive; the nearest finder only; undecodable data pass on; no check for None
  ¬ Is P (fun O x => do let g ← O.getData x.v; if O.isNone g then archive O x.n x.v else pure none) ∧
  ¬ Is P (fun O x => archive { O with data := fun a b => tryElse (O.data a b) (any O ["ImportError", "OSError"]) (pure O.none) pure } x.n x.v) ∧
  ¬ Is P (fun O x => archive { O with isA := fun e c => O.isA e c && c ≠ "SyntaxError" } x.n x.v) ∧
  ¬ Is P (fun O x => climb O x.v x.n x.v)
theorem archiveRow_proven : ArchiveRow := by
  have h : Is (A := fun _ _ => Option Str) (fun O x => ArchiveIs O x.n x.v) (fun O x => archive O x.n x.v) := fun _ _ _ _ _ O x s r => archive_iff O _ _ s r
  exact ⟨h, no id h { xa with v := .str (cs "/a") } (mod) (by decide +kernel),
    no id h { xa with v := .str (cs "/a/b") } (mod { obj := [(0, .ok (.obj 1)), (0, .error 0)] }) (by decide +kernel),
    no id h { xa with v := .str (cs "/a") } (mod { obj := [(0, .ok (.obj 1))], text := [(0, .error 4)] }) (by decide +kernel),
    no id h { xa with v := .str (cs "/a") } (mod { finders := false }) (by decide +kernel)⟩

namespace Wrong
section
variable {ω V T F C : Type} (O : Ops ω V T F C)
/-- The old entry comes back if there are no lines. -/
def restore (n : Nat) (f : Str) (g : Globals V) : EM (Mod ω V T) (List Str) := do
  let e ← get f
  let l ← updatecache O n f g
  match l, e with | [], some e => do store f e; pure [] | l, _ => pure l
/-- The lazy entry is not used. -/
def forget (n : Nat) (f : Str) (g : Globals V) : EM (Mod ω V T) (List Str) := do let _ ← pop f; updatecache O n f g
end
end Wrong
def UpdateRow : Prop :=
  let P : Outcome Lines := fun O x => UpdateIs O x.n x.f x.g
  Is P (fun O x => updatecache O x.n x.f x.g) ∧
  -- the old entry stays without lines; the lazy entry is not used; a ValueError passes; no archive; no newline at the end; sys.path for absolute names
  ¬ Is P (fun O x => Wrong.restore O x.n x.f x.g) ∧ ¬ Is P (fun O x => Wrong.forget O x.n x.f x.g) ∧
  ¬ Is P (fun O x => updatecache { O with isA := fun e c => O.isA e c && c ≠ "ValueError" } x.n x.f x.g) ∧
  ¬ Is P (fun O x => updatecache { O with importers := pure false } x.n x.f x.g) ∧
  ¬ Is P (fun O x => do let l ← updatecache O x.n x.f x.g; pure (if l = [[10]] then [] else l)) ∧
  ¬ Is P (fun O x => updatecache { O with isabs := fun _ => pure false } x.n x.f x.g)
theorem updateRow_proven : UpdateRow := by
  have h : Is (A := Lines) (fun O x => UpdateIs O x.n x.f x.g) (fun O x => updatecache O x.n x.f x.g) := fun _ _ _ _ _ O x s r => update_iff O _ _ _ s r
  exact ⟨h, no id h xa (mod { stat := [(0, .error 2)] } [(cs "/a", file 1 "x\n" "/a")]) (by decide +kernel),
    no id h xa (mod { stat := [(0, .error 0)], text := [(0, .ok (some (cs "t")))] } [(cs "/a", .lazy (.obj 1) (.obj 2))]) (by decide +kernel),
    no id h xa (mod { stat := [(0, .error 2)] }) (by decide +kernel), no id h xa (mod { stat := [(0, .error 0)] }) (by decide +kernel),
    no id h xa (mod) (by decide +kernel), no id h xa (mod { stat := [(0, .error 0)], dirs := [.obj 1] }) (by decide +kernel)⟩
def GetlinesRow : Prop :=
  let P : Outcome Lines := fun O x => GetlinesIs O x.n x.f x.g
  Is P (fun O x => getlines O x.n x.f x.g) ∧
  -- always read; the cache kept after a MemoryError; every exception caught; also an entry without lines read again
  ¬ Is P (fun O x => updatecache O x.n x.f x.g) ∧
  ¬ Is P (fun O x => do match ← get x.f with
    | some (.full _ _ l _) => pure l
    | _ => tryElse (updatecache O x.n x.f x.g) (any O ["MemoryError"]) (pure []) pure) ∧
  ¬ Is P (fun O x => tryElse (getlines O x.n x.f x.g) (fun _ => true) (pure []) pure) ∧
  ¬ Is P (fun O x => do let l ← getlines O x.n x.f x.g; if l = [] then updatecache O x.n x.f x.g else pure l)
theorem getlinesRow_proven : GetlinesRow := by
  have h : Is (A := Lines) (fun O x => GetlinesIs O x.n x.f x.g) (fun O x => getlines O x.n x.f x.g) := fun _ _ _ _ _ O x s r => getlines_iff O _ _ _ s r
  exact ⟨h, no id h xa (mod {} [(cs "/a", file 1 "x\n" "/a")]) (by decide +kernel),
    no id h xa (mod { stat := [(0, .error 5)] } [(cs "/b", file 1 "x\n" "/b")]) (by decide +kernel), no id h xa (mod { stat := [(0, .error 8)] }) (by decide +kernel),
    no id h xa (mod {} [(cs "/a", .full 0 none [] .none)]) (by decide +kernel)⟩
def GetlineRow : Prop :=
  let P : Outcome Line := fun O x => GetlineIs O x.n x.f x.lineno x.g
  Is P (fun O x => getline O x.n x.f x.lineno x.g) ∧
  -- counted from 0; from the end below 1; nothing read below 1
  ¬ Is P (fun O x => getline O x.n x.f (x.lineno + 1) x.g) ∧
  ¬ Is P (fun O x => do let l ← getlines O x.n x.f x.g; pure (if x.lineno < 0 then pick l (l.length + x.lineno + 1) else pick l x.lineno)) ∧
  ¬ Is P (fun O x => if x.lineno < 1 then pure [] else getline O x.n x.f x.lineno x.g)
theorem getlineRow_proven : GetlineRow := by
  have h : Is (A := Line) (fun O x => GetlineIs O x.n x.f x.lineno x.g) (fun O x => getline O x.n x.f x.lineno x.g) := fun _ _ _ _ _ O x s r => getline_iff O _ _ _ _ s r
  exact ⟨h, no id h xa (mod {} [(cs "/a", file 1 "x\n" "/a")]) (by decide +kernel), no id h { xa with lineno := -1 } (mod {} [(cs "/a", file 1 "x\n" "/a")]) (by decide +kernel),
    no id h { xa with lineno := 0 } (mod) (by decide +kernel)⟩

/-! ### `checkcache`, `clearcache` -/

def CheckcacheRow : Prop :=
  let P : Outcome Nothing := fun O x => CheckcacheIs O x.name
  Is P (fun O x => checkcache O x.name) ∧
  -- always all; the times not compared; an OSError keeps the entry; a ValueError passes; the first name only
  ¬ Is P (fun O _ => checkcache O none) ∧ ¬ Is P (fun O x => checkcache { O with same := fun _ _ => true } x.name) ∧
  ¬ Is P (fun O x => checkcache { O with stat := fun v => tryElse (O.stat v) (any O ["OSError"]) (O.stat v) pure } x.name) ∧
  ¬ Is P (fun O x => checkcache { O with isA := fun e c => O.isA e c && c ≠ "ValueError" } x.name) ∧
  ¬ Is P (fun O x => match x.name with | none => fun s => checkAll O ((s.cache.map (·.1)).take 1) s | f => checkcache O f)
theorem checkcacheRow_proven : CheckcacheRow := by
  have h : Is (A := Nothing) (fun O x => CheckcacheIs O x.name) (fun O x => checkcache O x.name) := fun _ _ _ _ _ O x s r => checkcache_iff O _ s r
  exact ⟨h, no id h { x0 with name := some (cs "/a") } (mod {} [(cs "/b", file 2 "x\n" "/b")]) (by decide +kernel),
    no id h x0 (mod {} [(cs "/b", file 2 "x\n" "/b")]) (by decide +kernel), no id h x0 (mod { stat := [(0, .error 0)] } [(cs "/b", file 1 "x\n" "/b")]) (by decide +kernel),
    no id h x0 (mod { stat := [(0, .error 2)] } [(cs "/b", file 1 "x\n" "/b")]) (by decide +kernel),
    no id h x0 (mod {} [(cs "/a", file 1 "x\n" "/a"), (cs "/b", file 2 "x\n" "/b")]) (by decide +kernel)⟩
/-- The cache is empty; the interactive one stays. -/
def ClearRow : Prop :=
  let P : Outcome Nothing := fun _ _ s r => r.1 = .ok () ∧ r.2.cache = [] ∧ r.2.inter = s.inter ∧ r.2.ext = s.ext
  Is P (fun _ _ => clearcache) ∧ ¬ Is P (fun _ _ s => (.ok (), { s with cache := [], inter := [] })) ∧ ¬ Is P (fun O _ => checkcache O none) ∧
  ¬ Is P (fun _ _ s => (.ok (), { s with cache := s.cache.filter fun p => match p.2 with | .lazy _ _ => true | _ => false }))
theorem clearRow_proven : ClearRow := by
  have h : Is (A := Nothing) (fun _ _ s r => r.1 = .ok () ∧ r.2.cache = [] ∧ r.2.inter = s.inter ∧ r.2.ext = s.ext) (fun _ _ => clearcache) := by
    rintro ω V T F C O x s ⟨a, c, i, e⟩
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; dsimp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
    · intro h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨h, no id h x0 (mod {} [] [((cs "f", cs "q", 1), file 1 "x\n" "f")]) (by decide +kernel), no id h x0 (mod {} [(cs "/a", file 1 "x\n" "/a")]) (by decide +kernel),
    no id h x0 (mod {} [(cs "/a", .lazy (.obj 1) (.obj 2))]) (by decide +kernel)⟩

/-! ### Interactive source -/

namespace Wrong
section
variable {ω V T F C : Type} (O : Ops ω V T F C)
/-- The lines for a key of another form. -/
def lines (same : C → Key → Bool) (c : C) : EM (Mod ω V T) (List Str) := fun s =>
  match s.inter.find? fun p => same c p.1 with | some (_, .full _ _ l _) => (.ok l, s) | _ => (.ok [], s)
end
end Wrong
/-- The three parts of the key are needed: a code object that has only two of them in common finds nothing. -/
def CodeLinesRow : Prop :=
  let P : Outcome Lines := fun O x => CodeLinesIs O x.c
  Is P (fun O x => codeLines O x.c) ∧ ¬ Is P (fun O x => Wrong.lines (fun c k => O.filename c = k.1 && O.qualname c = k.2.1) x.c) ∧
  ¬ Is P (fun O x => Wrong.lines (fun c k => O.filename c = k.1 && O.firstline c = k.2.2) x.c) ∧
  ¬ Is P (fun O x => Wrong.lines (fun c k => O.qualname c = k.2.1 && O.firstline c = k.2.2) x.c) ∧ ¬ Is P (fun O x => getlines O x.n (O.filename x.c) .none)
def inter (f q : String) (l : Int) : M := mod {} [] [((cs f, cs q, l), file 1 "x\n" "f")]
theorem codeLinesRow_proven : CodeLinesRow := by
  have h : Is (A := Lines) (fun O x => CodeLinesIs O x.c) (fun O x => codeLines O x.c) := fun _ _ _ _ _ O x s r => codeLines_iff O _ s r
  exact ⟨h, no id h x0 (inter "f" "q" 2) (by decide +kernel), no id h x0 (inter "f" "r" 1) (by decide +kernel), no id h x0 (inter "g" "q" 1) (by decide +kernel),
    no id h x0 (inter "f" "q" 1) (by decide +kernel)⟩
def CodeLineRow : Prop :=
  let P : Outcome Line := fun O x => CodeLineIs O x.c x.lineno
  Is P (fun O x => codeLine O x.c x.lineno) ∧ ¬ Is P (fun O x => codeLine O x.c (x.lineno + 1)) ∧
  ¬ Is P (fun O x => codeLine O x.c (x.lineno - O.firstline x.c + 1)) ∧ ¬ Is P (fun O x => getline O x.n (O.filename x.c) x.lineno .none)
theorem codeLineRow_proven : CodeLineRow := by
  have h : Is (A := Line) (fun O x => CodeLineIs O x.c x.lineno) (fun O x => codeLine O x.c x.lineno) := fun _ _ _ _ _ O x s r => codeLine_iff O _ _ s r
  exact ⟨h, no id h x0 (inter "f" "q" 1) (by decide +kernel), no id h { x0 with c := .code (cs "f") (cs "q") 2 [] } (inter "f" "q" 2) (by decide +kernel),
    no id h x0 (inter "f" "q" 1) (by decide +kernel)⟩
def RegisterRow : Prop :=
  let P : Outcome Nothing := fun O x => RegisterIs O x.n x.c x.text x.v
  Is P (fun O x => registerCode O x.n x.c x.text x.v) ∧
  -- the object alone; no newlines; only the direct constants; old entries kept
  ¬ Is P (fun O x => registerCode { O with consts := fun _ => [] } x.n x.c x.text x.v) ∧
  ¬ Is P (fun O x => register O (.full x.text.length none (O.splitlines x.text) x.v) x.n [x.c]) ∧
  ¬ Is P (fun O x => do
    registerCode { O with consts := fun _ => [] } x.n x.c x.text x.v
    for k in (O.consts x.c).filterMap O.code do registerCode { O with consts := fun _ => [] } x.n k x.text x.v) ∧
  ¬ Is P (fun O x s => match registerCode O x.n x.c x.text x.v s with | (r, t) => (r, { t with inter := if s.inter.isEmpty then t.inter else s.inter }))
def nested : Val := .code (cs "f") (cs "q") 1 [.none, .code (cs "f") (cs "r") 2 [.code (cs "f") (cs "s") 3 []]]
theorem registerRow_proven : RegisterRow := by
  have h : Is (A := Nothing) (fun O x => RegisterIs O x.n x.c x.text x.v) (fun O x => registerCode O x.n x.c x.text x.v) := fun _ _ _ _ _ O x s r => registerCode_iff O _ _ _ _ s r
  exact ⟨h, no id h { x0 with c := nested } (mod) (by decide +kernel), no id h { x0 with text := cs "x" } (mod) (by decide +kernel),
    no id h { x0 with c := nested } (mod) (by decide +kernel), no id h x0 (inter "g" "q" 1) (by decide +kernel)⟩
end PyLean.CoreLibs.LineMod
