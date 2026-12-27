import PyLean.TextLibs.Ta.InfoLaws

/-!
The small methods of `TarInfo`, and wrong functions, written by hand, for these, `replace`, the filters and their laws.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite)

/-! ### The small methods -/

/-- A new object has these seventeen attributes; `_tarfile`, `_sparse_structs` and `_link_target` are not set. -/
def InfoInitSpec (f : ∀ {F : Type}, T → TI F) : Prop := ∀ (F : Type) (name : T),
  (f name : TI F) = ⟨name, some 420, some 0, some 0, 0, .int 0, 0, [48], [], some [], some [], 0, 0, 0, 0, [], none, none, none, none⟩
theorem infoInit_spec : InfoInitSpec tiInit := fun _ _ => rfl
/-- Which types are what; nothing else of the object matters, but for `issparse`, which only looks at `sparse`. -/
def TypesSpec (reg file dir sym lnk chr blk fifo sparse dev : ∀ {F : Type}, TI F → Bool) : Prop := ∀ (F : Type) (t : TI F),
  (reg t = true ↔ t.type = [48] ∨ t.type = [0] ∨ t.type = [55] ∨ t.type = [83]) ∧ (file t = true ↔ t.type = [48] ∨ t.type = [0] ∨ t.type = [55] ∨ t.type = [83]) ∧ (dir t = true ↔ t.type = [53]) ∧ (sym t = true ↔ t.type = [50]) ∧ (lnk t = true ↔ t.type = [49]) ∧
  (chr t = true ↔ t.type = [51]) ∧ (blk t = true ↔ t.type = [52]) ∧ (fifo t = true ↔ t.type = [54]) ∧ (sparse t = true ↔ t.sparse ≠ none) ∧ (dev t = true ↔ t.type = [51] ∨ t.type = [52] ∨ t.type = [54])
theorem types_spec : TypesSpec isreg isfile isdir issym islnk ischr isblk isfifo issparse isdev := by
  intro F t; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [isreg, isfile, isdir, issym, islnk, ischr, isblk, isfifo, issparse, isdev, Option.isSome_iff_ne_none]
/-- The least multiple of 512 that is not below the number; a negative number is refused. -/
def BlockSpec (f : Int → Py Int) : Prop := (∀ n < 0, f n = .error (hdrErr "invalid offset")) ∧ ∀ n, 0 ≤ n → ∃ r, f n = .ok r ∧ 512 ∣ r ∧ n ≤ r ∧ r < n + 512
theorem block_spec : BlockSpec block := by
  refine ⟨fun n h => by unfold block; rw [if_pos h], fun n h => ?_⟩
  unfold block; rw [if_neg (by omega)]; dsimp only
  have e1 : n.fdiv 512 = n / 512 := Int.fdiv_eq_ediv_of_nonneg n (by decide)
  have e2 : n.fmod 512 = n % 512 := Int.fmod_eq_emod_of_nonneg n (by decide)
  refine ⟨_, rfl, ⟨_, Int.mul_comm _ _⟩, ?_, ?_⟩ <;> rw [e1, e2] <;> split <;> omega
/-- `path` is the attribute `name` and `linkpath` is `linkname`, to read and to set; no other attribute changes. -/
def PathSpec (p : ∀ {F : Type}, TI F → T) (sp : ∀ {F : Type}, TI F → T → TI F) (l : ∀ {F : Type}, TI F → T) (sl : ∀ {F : Type}, TI F → T → TI F) : Prop := ∀ (F : Type) (t : TI F) (x : T), p t = t.name ∧ sp t x = { t with name := x } ∧ l t = t.linkname ∧ sl t x = { t with linkname := x }
theorem path_spec : PathSpec getPath setPath getLinkpath setLinkpath := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
/-- `<`, the name of the class, the `repr` of the name, ` at 0x` and the identity in base 16 with small letters, `>`. No other attribute matters. -/
def ReprSpec (f : ∀ {F : Type}, T → Nat → TI F → T) : Prop := ∀ (F : Type) (cls : T) (id : Nat) (t : TI F), f cls id t = cs "<" ++ cls ++ [32] ++ UnicodeObj.unicodeRepr t.name ++ cs " at 0x" ++ (Nat.toDigits 16 id).map Char.toNat ++ cs ">"
theorem repr_spec : ReprSpec tiRepr := fun _ _ _ _ => by unfold tiRepr hexT; simp [cs]
section
variable {U F : Type} (warn : String → String → Int → M U Unit)
def warnText : String := "The undocumented \"tarfile\" attribute of TarInfo objects is deprecated and will be removed in Python 3.16"
/-- The warning first, which may raise; then `_tarfile`, or the AttributeError if it was never set -/
def GetTarfileIs (_ : Unit) (s : TI F × U) (R : Sh.Res (TI F × U) PyExc (Option F)) : Prop := Out (Err R) (warn warnText "DeprecationWarning" 2) s fun _ s => match s.1.tarfile with | some f => Ret R f s | none => Err R (.named "AttributeError" "'tarfile.TarInfo' object has no attribute '_tarfile'") s
/-- The warning first; if it raises nothing is set. -/
def SetTarfileIs (f : Option F) (s : TI F × U) (R : Sh.Res (TI F × U) PyExc Unit) : Prop := Out (Err R) (warn warnText "DeprecationWarning" 2) s fun _ s => Ret R () ({ s.1 with tarfile := some f }, s.2)
theorem getTarfile_only : Only (GetTarfileIs warn) fun (_ : Unit) => (getTarfile warn : M (TI F × U) (Option F)) := by
  intro _ s R; rw [run_iff]; unfold GetTarfileIs getTarfile; pushO []
  refine tries_congr (fun _ u => ?_) fun _ _ => Iff.rfl
  cases s.1.tarfile <;> simp only [tries_pure, tries_raise]
theorem setTarfile_only : Only (SetTarfileIs (F := F) warn) (setTarfile warn) := by
  intro f s R; rw [run_iff]; unfold SetTarfileIs setTarfile; pushO []; exact Iff.rfl
end

/-! ### Wrong functions -/

local macro "ko" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))
abbrev I := TI Nat
def fil (n : String) : I := tiInit (cs n)
/-- Every step is kept in the state. `normpath` knows three paths. -/
def pw (sep : Nat := 47) : PathW (List (List T)) Nat where
  sep := sep
  realpath p := fun s => (.ok p, s ++ [[cs "real", p]])
  isabs p := fun s => (.ok (decide (p.head? = some 47)), s ++ [[cs "abs", p]])
  normpath p := fun s => (.ok (if p = cs "a/../b" then cs "b" else if p = cs "a/.." then cs "." else if p = cs "l//m" then cs "l/m" else p), s ++ [[cs "norm", p]])
  join p q := fun s => (.ok (q.foldl (fun p q => p ++ [47] ++ q) p), s ++ [cs "join" :: p :: q])
  dirname p := fun s => (.ok (p.take 1), s ++ [[cs "dir", p]])
  commonpath p d := fun s => (.ok (if d.isPrefixOf p = true ∧ cs "/d/../x" ≠ p then d else [47]), s ++ [[cs "common", p, d]])
  copy deep t := fun s => (.ok t, s ++ [[cs "copy", if deep = true then [1] else [0]]])
def lnk (n l : String) (ty : Nat := 50) : I := { fil n with type := [ty], linkname := cs l }
def d0 : T := cs "/d"
theorem attrs_wrong : let w (g : I × T × Bool → M (List (List T)) Repl) : Prop := Only (fun (a : I × T × Bool) s R => AttrsIs pw a.1 a.2.1 a.2.2 s (Ret R) (Err R)) g
    let f := fun (a : I × T × Bool) => filteredAttrs pw a.1 a.2.1 a.2.2
    (¬w fun a => f ({ a.1 with name := a.1.name.dropWhile (· = 47) }, a.2)) ∧ (¬w fun a => do let r ← f a; return { r with mode := none }) ∧ (¬w fun a => f (a.1, a.2.1, true)) ∧
    (¬w fun a => filteredAttrs { pw with commonpath := fun p d s => (.ok d, s ++ [[cs "common", p, d]]) } a.1 a.2.1 a.2.2) ∧ (¬w fun a => do let r ← f a; return { r with linkname := none }) ∧ (¬w fun a => do let _ ← pw.realpath a.2.1; f a) ∧
    (¬w fun a => if a.1.type = [51] then f ({ a.1 with type := [48] }, a.2) else f a) ∧ (¬w fun a => do let r ← f a; return { r with uid := if a.2.2 = true then some none else none }) ∧ ¬w fun a => filteredAttrs { pw with dirname := fun _ s => (.ok [], s ++ [[]]) } a.1 a.2.1 a.2.2 :=
  ⟨ko (attrs_only pw), (fil "/a", d0, true), [], ko (attrs_only pw), ({ fil "a" with mode := some 0o777 }, d0, true), [], ko (attrs_only pw), (fil "a", d0, false), [], ko (attrs_only pw), (fil "../x", d0, true), [], ko (attrs_only pw), (lnk "a" "l//m", d0, true), [],
    ko (attrs_only pw), (fil "a", d0, true), [], ko (attrs_only pw), ({ fil "a" with type := [51] }, d0, true), [], ko (attrs_only pw), ({ fil "a" with uid := none }, d0, true), [], ko (attrs_only pw), (lnk "a/q" "l", d0, true), []⟩
/-- The body of the first is constant: it gives the member and looks at nothing. -/
def TrustedSpec (f : ∀ {U F : Type}, TI F → T → M U (Bool × TI F)) : Prop := ∀ (U F : Type) (t : TI F) (dest : T) (s : U), f t dest s = (.ok (true, t), s)
theorem trusted_spec : TrustedSpec fullyTrusted := fun _ _ _ _ _ => rfl
theorem trusted_wrong : ¬TrustedSpec fun t _ => pure (true, { t with mode := none }) := fun h => absurd (h Unit Nat (fil "a") [] ()) (by decide +kernel)
theorem tar_wrong : let w := fun g => Only (FilterIs (F := Nat) pw false) g
    (¬w fun a => dataFilter pw a.1 a.2) ∧ (¬w fun a => do let r ← tarFilter pw a.1 a.2; return (false, r.2)) ∧ (¬w fun a => tarFilter { pw with copy := fun _ => pw.copy true } a.1 a.2) ∧ ¬w fun a => pure (true, a.1) :=
  ⟨ko (filter_only pw false), (fil "a", d0), [], ko (filter_only pw false), (fil "a", d0), [], ko (filter_only pw false), (fil "/a", d0), [], ko (filter_only pw false), (fil "/a", d0), []⟩
theorem data_wrong : let w := fun g => Only (FilterIs (F := Nat) pw true) g
    (¬w fun a => tarFilter pw a.1 a.2) ∧ (¬w fun a => do let r ← dataFilter pw a.1 a.2; return (r.1, { r.2 with uname := a.1.uname })) ∧ (¬w fun a => do let r ← dataFilter pw a.1 a.2; return (r.1, { r.2 with mtime := .none })) ∧ ¬w fun a => do let r ← dataFilter pw a.1 a.2; return (true, r.2) :=
  ⟨ko (filter_only pw true), (fil "a", d0), [], ko (filter_only pw true), (fil "a", d0), [], ko (filter_only pw true), (fil "a", d0), [], ko (filter_only pw true), (fil "a", d0), []⟩
/-- `os.path` as functions for names without anything special -/
def plain : Paths where
  real p := .ok p
  norm p := p
  dir _ := []
  join p q := q.foldl (fun p q => p ++ [47] ++ q) p
  common _ d := .ok d
theorem keeps_wrong : (¬KeepsLaw (fun W t d => do let r ← tarFilter W t d; return (r.1, { r.2 with size := 0 })) dataFilter) ∧ (¬KeepsLaw tarFilter fun W t d => do let r ← dataFilter W t d; return (r.1, { r.2 with uid := t.uid })) ∧
    ¬KeepsLaw tarFilter fun W t d => do let r ← dataFilter W t d; return (r.1, { r.2 with mode := t.mode }) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := ((h Unit Nat (pureW plain Nat) (fun _ _ => ⟨(), rfl⟩) { fil "a" with size := 5 } { fil "a" with size := 0 } d0 () () true).1 (by decide +kernel)).1.1; exact absurd this (by decide +kernel)
  · have := ((h Unit Nat (pureW plain Nat) (fun _ _ => ⟨(), rfl⟩) (fil "a") { fil "a" with gid := none, uname := none, gname := none } d0 () () false).2 (by decide +kernel)).1.1; exact absurd this (by decide +kernel)
  · have := ((h Unit Nat (pureW plain Nat) (fun _ _ => ⟨(), rfl⟩) { fil "a" with type := [53] } { fil "a" with type := [53], uid := none, gid := none, uname := none, gname := none } d0 () () false).2 (by decide +kernel)).1.2.2.2; simp [isreg, islnk, fil, tiInit] at this
theorem twice_wrong : (¬TwiceLaw fun W t d => do let r ← dataFilter W t d; return (false, r.2)) ∧ ¬TwiceLaw fun W t d => do let r ← dataFilter W t d; return (r.1 && t.size == 0, { r.2 with size := r.2.size + 1 }) := by
  have hn : plain.Norm := ⟨fun _ => rfl, fun _ => Iff.rfl⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact absurd (h Nat plain hn { fil "a" with uid := none, gid := none, uname := none, gname := none } { fil "a" with uid := none, gid := none, uname := none, gname := none } d0 false (by decide +kernel)) (by decide +kernel)
  · exact absurd (h Nat plain hn (fil "a") { fil "a" with uid := none, gid := none, uname := none, gname := none, size := 1 } d0 false (by decide +kernel)) (by decide +kernel)
def cp : Bool → I → M (List Bool) I := fun d t s => (.ok t, s ++ [d])
theorem replace_wrong : (¬Only (ReplaceIs cp) fun a => tiReplace cp a.1 a.2.1 false) ∧ (¬Only (ReplaceIs cp) fun a => tiReplace cp a.1 { a.2.1 with gname := a.2.1.uname } a.2.2) ∧
    (¬Only (ReplaceIs cp) fun a => do let r ← tiReplace cp a.1 a.2.1 a.2.2; return { r with uid := if a.2.1.uid = some none then a.1.uid else r.uid }) ∧ ¬Only (ReplaceIs cp) fun a => tiReplace cp a.1 { a.2.1 with name := none } a.2.2 :=
  ⟨ko (replace_only cp), (fil "a", {}, true), [], ko (replace_only cp), (fil "a", { uname := some none }, true), [], ko (replace_only cp), (fil "a", { uid := some none }, true), [], ko (replace_only cp), (fil "a", { name := some [] }, true), []⟩
theorem infoInit_wrong : ¬InfoInitSpec fun {F} n => ({ (tiInit n : TI F) with tarfile := some none } : TI F) := fun h => absurd (h Nat []) (by decide +kernel)
def ty (n : Nat) : I := { fil "a" with type := [n] }
/-- Three for each test: a type more, a type less, and one that is always so -/
theorem types_wrong : let w := fun (a b c d e f g h i j : ∀ {F : Type}, TI F → Bool) => ¬TypesSpec a b c d e f g h i j
    w (fun t => decide (t.type = [48])) isfile isdir issym islnk ischr isblk isfifo issparse isdev ∧ w (fun t => isreg t || isdir t) isfile isdir issym islnk ischr isblk isfifo issparse isdev ∧ w (fun _ => true) isfile isdir issym islnk ischr isblk isfifo issparse isdev ∧
    w isreg (fun t => decide (t.type = [48])) isdir issym islnk ischr isblk isfifo issparse isdev ∧ w isreg (fun t => isreg t || islnk t) isdir issym islnk ischr isblk isfifo issparse isdev ∧ w isreg (fun _ => true) isdir issym islnk ischr isblk isfifo issparse isdev ∧
    w isreg isfile issym issym islnk ischr isblk isfifo issparse isdev ∧ w isreg isfile (fun t => isdir t || isreg t) issym islnk ischr isblk isfifo issparse isdev ∧ w isreg isfile (fun _ => false) issym islnk ischr isblk isfifo issparse isdev ∧
    w isreg isfile isdir islnk islnk ischr isblk isfifo issparse isdev ∧ w isreg isfile isdir (fun t => issym t || islnk t) islnk ischr isblk isfifo issparse isdev ∧ w isreg isfile isdir (fun _ => false) islnk ischr isblk isfifo issparse isdev ∧
    w isreg isfile isdir issym issym ischr isblk isfifo issparse isdev ∧ w isreg isfile isdir issym (fun t => issym t || islnk t) ischr isblk isfifo issparse isdev ∧ w isreg isfile isdir issym (fun _ => false) ischr isblk isfifo issparse isdev ∧
    w isreg isfile isdir issym islnk isblk isblk isfifo issparse isdev ∧ w isreg isfile isdir issym islnk isdev isblk isfifo issparse isdev ∧ w isreg isfile isdir issym islnk (fun _ => false) isblk isfifo issparse isdev ∧
    w isreg isfile isdir issym islnk ischr ischr isfifo issparse isdev ∧ w isreg isfile isdir issym islnk ischr isdev isfifo issparse isdev ∧ w isreg isfile isdir issym islnk ischr (fun _ => false) isfifo issparse isdev ∧
    w isreg isfile isdir issym islnk ischr isblk isblk issparse isdev ∧ w isreg isfile isdir issym islnk ischr isblk isdev issparse isdev ∧ w isreg isfile isdir issym islnk ischr isblk (fun _ => false) issparse isdev ∧
    w isreg isfile isdir issym islnk ischr isblk isfifo (fun t => decide (t.type = [83])) isdev ∧ w isreg isfile isdir issym islnk ischr isblk isfifo (fun t => decide (t.sparse ≠ none ∧ t.sparse ≠ some [])) isdev ∧ w isreg isfile isdir issym islnk ischr isblk isfifo (fun _ => false) isdev ∧
    w isreg isfile isdir issym islnk ischr isblk isfifo issparse (fun t => ischr t || isblk t) ∧ w isreg isfile isdir issym islnk ischr isblk isfifo issparse (fun t => !isreg t) ∧ w isreg isfile isdir issym islnk ischr isblk isfifo issparse (fun _ => true) := by
  have at_ := fun (a b c d e f g h i j : ∀ {F : Type}, TI F → Bool) (H : TypesSpec a b c d e f g h i j) (t : I) => H Nat t
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals first
    | exact absurd (h Nat (ty 48)) (by decide +kernel)
    | exact absurd (h Nat (ty 0)) (by decide +kernel)
    | exact absurd (h Nat (ty 49)) (by decide +kernel)
    | exact absurd (h Nat (ty 50)) (by decide +kernel)
    | exact absurd (h Nat (ty 51)) (by decide +kernel)
    | exact absurd (h Nat (ty 52)) (by decide +kernel)
    | exact absurd (h Nat (ty 53)) (by decide +kernel)
    | exact absurd (h Nat (ty 54)) (by decide +kernel)
    | exact absurd (h Nat (ty 83)) (by decide +kernel)
    | exact absurd (h Nat { ty 48 with sparse := some [] }) (by decide +kernel)
theorem block_wrong : (¬BlockSpec fun n => if n < 0 then .error (hdrErr "invalid offset") else .ok (n / 512 * 512)) ∧ (¬BlockSpec fun n => if n < 0 then .error (hdrErr "invalid offset") else .ok (n / 512 * 512 + 512)) ∧ ¬BlockSpec fun n => .ok ((n + 511) / 512 * 512) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, h1, _, h2, _⟩ := h.2 5 (by decide); rw [← Except.ok.inj h1] at h2; exact absurd h2 (by decide)
  · obtain ⟨r, h1, _, _, h2⟩ := h.2 512 (by decide); rw [← Except.ok.inj h1] at h2; exact absurd h2 (by decide)
  · exact absurd (h.1 (-1) (by decide)) (by decide +kernel)
/-- Three for each -/
theorem path_wrong : (∀ g ∈ ([fun t => t.linkname, fun t => t.name.dropWhile (· = 47), fun _ => []] : List (I → T)), ∃ t : I, g t ≠ getPath t) ∧ (∀ g ∈ ([fun t x => t, fun t x => { t with linkname := x }, fun t x => { t with name := x, linkname := x }] : List (I → T → I)), ∃ t : I, ∃ x, g t x ≠ setPath t x) ∧
    (∀ g ∈ ([fun t => t.name, fun t => if islnk t = true ∨ issym t = true then t.linkname else [], fun _ => []] : List (I → T)), ∃ t : I, g t ≠ getLinkpath t) ∧ ∀ g ∈ ([fun t x => t, fun t x => { t with name := x }, fun t x => { t with linkname := x, type := [50] }] : List (I → T → I)), ∃ t : I, ∃ x, g t x ≠ setLinkpath t x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  · exact ⟨⟨fil "a", by decide +kernel⟩, ⟨fil "/a", by decide +kernel⟩, ⟨fil "a", by decide +kernel⟩⟩
  · exact ⟨⟨fil "a", [98], by decide +kernel⟩, ⟨fil "a", [98], by decide +kernel⟩, ⟨fil "a", [98], by decide +kernel⟩⟩
  · exact ⟨⟨fil "a", by decide +kernel⟩, ⟨{ fil "a" with linkname := [98] }, by decide +kernel⟩, ⟨lnk "a" "b", by decide +kernel⟩⟩
  · exact ⟨⟨fil "a", [98], by decide +kernel⟩, ⟨fil "a", [98], by decide +kernel⟩, ⟨fil "a", [98], by decide +kernel⟩⟩
theorem repr_wrong : (¬ReprSpec fun c i t => tiRepr c i { t with name := t.linkname }) ∧ (¬ReprSpec fun _ i t => tiRepr (cs "TarInfo") i t) ∧ ¬ReprSpec fun c i t => tiRepr c (i % 16) t :=
  ⟨fun h => absurd ((h Nat [] 0 (fil "a")).trans (repr_spec Nat [] 0 (fil "a")).symm) (by decide +kernel), fun h => absurd ((h Nat [] 0 (fil "a")).trans (repr_spec Nat [] 0 (fil "a")).symm) (by decide +kernel), fun h => absurd ((h Nat [] 17 (fil "a")).trans (repr_spec Nat [] 17 (fil "a")).symm) (by decide +kernel)⟩
/-- `warn`: kept in the state; it raises if there is one before. -/
def wr : String → String → Int → M (List (String × String × Int)) Unit := fun a b c s => (if s = [] then .ok () else .error (.named "DeprecationWarning" a), s ++ [(a, b, c)])
theorem tarfile_wrong : (¬Only (GetTarfileIs wr) fun (_ : Unit) => (do return (← self_).tarfile.getD none : M (I × _) (Option Nat))) ∧ (¬Only (GetTarfileIs wr) fun (_ : Unit) => (do low (wr warnText "DeprecationWarning" 2); return (← self_).tarfile.getD none : M (I × _) (Option Nat))) ∧
    (¬Only (GetTarfileIs wr) fun (_ : Unit) => (getTarfile fun a b _ => wr a b 1 : M (I × _) (Option Nat))) ∧
    (¬Only (SetTarfileIs wr) fun f => (set_ fun t => { t with tarfile := some f } : M (I × _) Unit)) ∧ (¬Only (SetTarfileIs wr) fun f => (do set_ fun t => { t with tarfile := some f }; low (wr warnText "DeprecationWarning" 2) : M (I × _) Unit)) ∧
    ¬Only (SetTarfileIs wr) fun f => (setTarfile (fun a _ c => wr a "FutureWarning" c) f : M (I × _) Unit) :=
  ⟨ko (getTarfile_only wr), (), (fil "a", []), ko (getTarfile_only wr), (), (fil "a", []), ko (getTarfile_only wr), (), (fil "a", []), ko (setTarfile_only wr), none, (fil "a", []), ko (setTarfile_only wr), none, (fil "a", [("", "", 0)]), ko (setTarfile_only wr), none, (fil "a", [])⟩
end PyLean.TextLibs.Ta
