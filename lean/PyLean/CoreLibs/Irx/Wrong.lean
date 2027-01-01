import PyLean.CoreLibs.Irx.Proofs

/-! Functions that the laws of Irx refuse, each with one change: one call in a small world has another answer, or leaves another state, than the law does; and the ordinary use of an extension module. -/

namespace PyLean.CoreLibs.Irx.Wrong
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Ixc (Val Base)
set_option synthInstance.maxSize 1000

/-- A call: its number in the list below, the current thread state, the exception that is set (0 for none), the arguments and a text -/
abbrev Ev := Nat × Nat × Nat × List Nat × T
structure Opts where
  /-- the numbers of the calls that fail, with the exception 90 + number; in `quiet` without one -/
  fails : List Nat := []
  quiet : List Nat := []
  cache : Option (Val Nat) := some ⟨1, none, 4, some (70, 0), 3⟩
  ran : Ran Nat := .single 31 1
  /-- whether a definition has m_size -1 -/
  noSize : Nat → Bool := fun d => d == 1
  verbose : Int := 0
  short : Bool := false
  token : Bool := false
  defOf : Option Nat := some 1
abbrev Log := List Ev
def o (x : Option Nat) : Nat := x.getD 999
/-- The event, and the exception when the call fails -/
def say (p : Opts) (k : Nat) (a : List Nat) (s : St Nat Log) (t : T := []) : St Nat Log :=
  { s with out := s.out ++ [(k, s.thread.id, s.cur.getD 0, a, t)], exc := fun n => if n = s.thread.id ∧ k ∈ p.fails then some (90 + k) else s.exc n }
def set (e : Option Nat) (s : St Nat Log) : St Nat Log := { s with exc := fun n => if n = s.thread.id then e else s.exc n }
def W0 (p : Opts := {}) : World Nat Log :=
  let bad (k : Nat) : Bool := decide (k ∈ p.fails) || decide (k ∈ p.quiet)
  let give (k : Nat) (a : List Nat) (s : St Nat Log) (x : Nat) : Option Nat × St Nat Log := (if bad k then none else some x, say p k a s)
  let rc (k : Nat) (a : List Nat) (s : St Nat Log) (t : T := []) : Int × St Nat Log := (if bad k then -1 else 0, say p k a s t)
  { main := 0
    call := fun c s => match c with
      | .addModule t n => give 1 [t.id, n] s 32
      | .moduleDict m => give 2 [m] s (m + 100)
      | .fromDef d sp => give 3 [d, sp] s 33
      | .fromSlots d sp => give 4 [d, sp] s 34
      | .copy x => give 5 [x] s (x + 200)
      | .internText t => give 6 t s 20
    num := fun c s => match c with
      | .indexSet i n m => rc 7 [i, n.toNat, m] s
      | .indexClear i n => rc 8 [i, n.toNat] s
      | .setItem m n v => rc 9 [m, n, v] s
      | .delItem m n => rc 10 [m, n] s
      | .dictUpdate a b => rc 11 [a, b] s
      | .addObject m t v => rc 12 [m, v] s t
      | .allowed n => rc 13 [o n] s
    eff := fun c s => match c with
      | .format _ t x => set (some 81) (say p 14 [x] s t)
      | .error c t => set (some (if c = .importError then 82 else 83)) (say p 15 [] s t)
      | .badCall n => set (some 84) (say p 16 [n] s)
      | .print => set none (say p 17 [] s)
      | .unraisable t => set none (say p 18 [] s t)
      | .applyError e n => set (some 85) (say p 19 [e.1, o e.2, o n] s)
      | .stderr t a b => say p 20 [a, b] s t
      | .threadClear t => say p 21 [t.id] s
      | .threadSwap t => say p 22 [t.id] s
      | .threadDelete t => say p 23 [t.id] s
      | .drop x => say p 24 [x] s
      | .setToken m n => say p 25 [m, n] s
      | .cacheDelete a b => say p 26 [a, b] s
    newThread := fun i w s => give 27 [i, w] s 9
    utf8 := fun x s => give 28 [x] s (x + 300)
    runInit := fun f i s => (p.ran, say p 29 [f, i.name] s)
    export' := fun f s => give 30 [f] s 61
    intern := fun i x s => (x + 400, say p 31 [i, x] s)
    cacheGet := fun a b s => (if bad 32 then none else p.cache, say p 32 [a, b] s)
    cacheSet := fun a b d f i m r g s => (if bad 33 then none else some ⟨d, f, i, m.map fun x => (x, 0), r⟩, say p 33 [a, b, d, o f, i.toNat, o m, r, g.toNat] s)
    cachedDict := fun v n q s => if bad 34 then none else some (o (s.base v.definition).mCopy + n + q)
    modules := fun i _ => 50 + i
    verbose := fun _ _ => p.verbose
    indexOk := fun _ _ _ => !p.short
    size := fun d _ => if p.noSize d then -1 else 8
    isMemoryError := fun e => e = 79
    isModule := fun m => m ≠ 5
    hasToken := fun _ _ => p.token
    defOf := fun _ _ => p.defOf
    bytes := fun x => x + 500 }
/-- A file 41 with the name 21, and a built-in module with the name 21 -/
def file : Info Nat := ⟨some 41, some 42, 21, 22, 41, 3, false, some 51⟩
def builtin : Info Nat := ⟨none, none, 21, 22, 21, 2, false, none⟩
def main : Thread := ⟨1, 0⟩
def sub : Thread := ⟨2, 1⟩
def v1 : Val Nat := ⟨1, none, 4, some (70, 0), 3⟩
def v2 : Val Nat := ⟨2, some 72, 5, none, 3⟩
def s0 (t : Thread := main) (e : Option Nat := none) : St Nat Log :=
  ⟨fun n => if n = t.id then e else none, t, fun d => if d = 1 then ⟨none, 4, some 70⟩ else if d = 2 then ⟨some 71, 5, none⟩ else ⟨none, 7, none⟩, []⟩
instance : DecidableEq Ev := inferInstanceAs (DecidableEq (Nat × Nat × Nat × List Nat × T))
/-- What of a state is compared -/
structure Seen where
  exc : Option Nat × Option Nat × Option Nat
  thread : Thread
  base : Base Nat × Base Nat
  log : Log
  deriving DecidableEq
def sees (s : St Nat Log) : Seen := ⟨(s.exc 1, s.exc 2, s.exc 9), s.thread, (s.base 1, s.base 2), s.out⟩
def see {A : Type} (x : A × St Nat Log) := (x.1, sees x.2)
abbrev seeO {A : Type} (x : Option (A × St Nat Log)) := x.map see
def sub9 : Thread := ⟨9, 0⟩

/-- The names of the calls, in their order -/
def calls (s : St Nat Log) : List (Nat × Nat) := s.out.map fun e => (e.1, e.2.1)
/-- The ordinary case. In the main interpreter the init function runs, the module gets its `__file__`, goes into the cache, into modules_by_index and into sys.modules, and is the result. In another interpreter all this happens in the main one, with a copy of the filename, and then the module 32 is made there from the cache. A definition is finished in the interpreter that asks. A module in the cache with m_size -1 is filled from the copy of its dict, and one with a state is made by its init function. -/
theorem run_use :
    (run_ (W0) main 72 file 10 59 (s0)).map (fun r => (r.1, r.2.exc 1, calls r.2)) = some (some 31, none, [(29, 1), (31, 1), (12, 1), (2, 1), (33, 1), (13, 1), (7, 1), (9, 1)]) ∧
    (run_ (W0) sub 72 file 10 59 (s0 sub)).map (fun r => (r.1, r.2.exc 2, calls r.2)) = some (some 32, none, [(27, 2), (22, 2), (29, 9), (5, 9), (31, 9), (12, 9), (2, 9), (33, 9), (24, 9), (21, 9), (22, 9), (23, 2), (13, 2), (28, 2), (13, 2), (1, 2), (2, 2), (11, 2), (7, 2)]) ∧
    (run_ (W0 { ran := .multi 3 }) main 72 file 10 59 (s0)).map (fun r => (r.1, calls r.2)) = some (some 33, [(29, 1), (3, 1)]) ∧
    (find_ (W0) main file (s0)).map (fun r => (r.1, calls r.2)) = some ((some 32, some v1), [(32, 1), (28, 1), (13, 1), (28, 1), (13, 1), (1, 1), (2, 1), (11, 1), (7, 1)]) ∧
    (reload_ (W0) main v2 file (s0)).map (fun r => (r.1, calls r.2)) = some (some 31, [(28, 1), (13, 1), (29, 1), (12, 1), (9, 1), (7, 1)]) := by decide +kernel
/-- The cases that read from NULL: the cache has no room for the module, or the init function gives a definition when the module is made once more. -/
theorem run_null : (run_ (W0 { fails := [33] }) main 72 file 10 59 (s0)).isNone = true ∧ (run_ (W0 { fails := [33] }) sub 72 file 10 59 (s0 sub)).isNone = true ∧ (reload_ (W0 { ran := .multi 2 }) main v2 file (s0)).isNone = true ∧ (update_ (W0) main 41 21 1 none (s0)).isNone = true := by decide +kernel
/-- Without memory for the copy of the filename, the thread state of the main interpreter stays. -/
theorem run_stays : (run_ (W0 { fails := [5] }) sub 72 file 10 59 (s0 sub)).map (fun r => (r.1, r.2.thread, r.2.exc 2, r.2.exc 9)) = some (none, sub9, none, some 95) := by decide +kernel

/-! ### switch_to_main_interpreter(): the new thread state is not the current one; a new one in the main interpreter too; the old one when there is no new one; the whence of a thread -/
theorem switchTo_wrong1 : ¬Law { fns with switchTo := fun W t s => let r := switchTo_ W t s; (r.1, { r.2 with thread := s.thread }) } := fun q => absurd (congrArg see (switchTo_det q (W0) sub (s0 sub))) (by decide +kernel)
theorem switchTo_wrong2 : ¬Law { fns with switchTo := fun W _ s => match W.newThread W.main 5 s with | (none, s) => (none, s) | (some n, s) => (some ⟨n, W.main⟩, swap W ⟨n, W.main⟩ s) } := fun q => absurd (congrArg see (switchTo_det q (W0) main (s0))) (by decide +kernel)
theorem switchTo_wrong3 : ¬Law { fns with switchTo := fun W t s => let r := switchTo_ W t s; (some (r.1.getD t), r.2) } := fun q => absurd (congrArg see (switchTo_det q (W0 { fails := [27] }) sub (s0 sub))) (by decide +kernel)
theorem switchTo_wrong4 : ¬Law { fns with switchTo := fun W => switchTo_ { W with newThread := fun i _ => W.newThread i 3 } } := fun q => absurd (congrArg see (switchTo_det q (W0) sub (s0 sub))) (by decide +kernel)
/-! ### switch_back_from_main_interpreter(): a MemoryError is printed; another exception is cleared; the exception is looked at after the swap; the module is given back after the swap; the thread state stays -/
theorem switchBack_wrong1 : ¬Law { fns with switchBack := fun W => switchBack_ { W with isMemoryError := fun _ => false } } := fun q => absurd (congrArg sees (switchBack_det q (W0) sub sub9 none (s0 sub9 (some 79)))) (by decide +kernel)
theorem switchBack_wrong2 : ¬Law { fns with switchBack := fun W => switchBack_ { W with isMemoryError := fun _ => true } } := fun q => absurd (congrArg sees (switchBack_det q (W0) sub sub9 none (s0 sub9 (some 78)))) (by decide +kernel)
theorem switchBack_wrong3 : ¬Law { fns with switchBack := fun W t m x s => switchBack_ W t m x { s with thread := t } } := fun q => absurd (congrArg sees (switchBack_det q (W0) sub sub9 none (s0 sub9 (some 78)))) (by decide +kernel)
theorem switchBack_wrong4 : ¬Law { fns with switchBack := fun W t m x s => let s := switchBack_ W t m none s; match x with | some x => W.eff (.drop x) s | none => s } := fun q => absurd (congrArg sees (switchBack_det q (W0) sub sub9 (some 31) (s0 sub9))) (by decide +kernel)
theorem switchBack_wrong5 : ¬Law { fns with switchBack := fun W => switchBack_ { W with eff := fun c s => match c with | .threadDelete _ => s | c => W.eff c s } } := fun q => absurd (congrArg sees (switchBack_det q (W0) sub sub9 none (s0 sub9))) (by decide +kernel)
/-! ### update_global_state_for_extension(): the main interpreter alone; always; the dict goes with an init function too; the origin is that of a file; a singlephase of NULL is nothing to do -/
theorem update_wrong1 : ¬Law { fns with update := fun W => update_ { W with size := fun _ _ => 0 } } := fun q => absurd (congrArg seeO (update_det q (W0) sub 41 21 1 (some ⟨none, 4, some 131, 3, false⟩) (s0 sub))) (by decide +kernel)
theorem update_wrong2 : ¬Law { fns with update := fun W => update_ { W with size := fun _ _ => -1 } } := fun q => absurd (congrArg seeO (update_det q (W0) sub 41 21 2 (some ⟨some 72, 4, none, 3, false⟩) (s0 sub))) (by decide +kernel)
theorem update_wrong3 : ¬Law { fns with update := fun W t p n d u s => match u with | none => update_ W t p n d none s | some u => if t.interp = W.main ∨ W.size d s.out = -1 then some (W.cacheSet p n d u.mInit u.mIndex u.mDict u.origin u.requiresGil s) else some (none, s) } := fun q => absurd (congrArg seeO (update_det q (W0) main 41 21 1 (some ⟨some 72, 4, some 131, 3, false⟩) (s0))) (by decide +kernel)
theorem update_wrong4 : ¬Law { fns with update := fun W t p n d u => update_ W t p n d (u.map fun u => { u with origin := 3 }) } := fun q => absurd (congrArg seeO (update_det q (W0) main 21 21 1 (some ⟨none, 4, none, 1, false⟩) (s0))) (by decide +kernel)
theorem update_wrong5 : ¬Law { fns with update := fun W t p n d u s => match u with | none => some (none, s) | u => update_ W t p n d u s } := fun q => absurd (congrArg seeO (update_det q (W0) main 41 21 1 none (s0))) (by decide +kernel)
/-! ### finish_singlephase_extension(): sys.modules first; its failure is not seen; the index of the definition and not that of the value; NULL for the modules is a failure -/
theorem finish_wrong1 : ¬Law { fns with finish := fun W t mod v name modules s => match modules with | none => finish_ W t mod v name none s | some m => let b := W.num (.setItem m name mod) s; if b.1 < 0 then (-1, b.2) else finish_ W t mod v name none b.2 } := fun q => absurd (congrArg see (finish_det q (W0) main 31 v1 21 (some 50) (s0))) (by decide +kernel)
theorem finish_wrong2 : ¬Law { fns with finish := fun W t mod v name modules s => let r := finish_ W t mod v name none s; if r.1 < 0 then r else match modules with | none => r | some m => (0, (W.num (.setItem m name mod) r.2).2) } := fun q => absurd (congrArg see (finish_det q (W0 { fails := [9] }) main 31 v1 21 (some 50) (s0))) (by decide +kernel)
theorem finish_wrong3 : ¬Law { fns with finish := fun W t mod v name modules s => finish_ W t mod { v with mIndex := (s.base v.definition).mIndex } name modules s } := fun q => absurd (congrArg see (finish_det q (W0) main 31 { v1 with mIndex := 6 } 21 (some 50) (s0))) (by decide +kernel)
theorem finish_wrong4 : ¬Law { fns with finish := fun W t mod v name modules s => let r := finish_ W t mod v name modules s; (if modules = none then -1 else r.1, r.2) } := fun q => by
  have := q.finish (W0) main 31 v1 21 none (s0)
  have := finish_iff.1 this
  exact absurd (congrArg Prod.fst this) (by decide +kernel)
/-! ### reload_singlephase_extension(): an interpreter that refuses is not asked; the module stays in sys.modules when it gets no place; m_init of the value is used; a failure with `__file__` is one; its exception stays; the module goes into sys.modules by the first way too -/
theorem reload_wrong1 : ¬Law { fns with reload := fun W => reload_ { W with num := fun c s => match c with | .allowed _ => (0, s) | c => W.num c s } } := fun q => absurd (congrArg seeO (reload_det q (W0 { fails := [13] }) main v1 file (s0))) (by decide +kernel)
theorem reload_wrong2 : ¬Law { fns with reload := fun W => reload_ { W with num := fun c s => match c with | .delItem _ _ => (0, s) | c => W.num c s } } := fun q => absurd (congrArg seeO (reload_det q (W0 { fails := [7] }) main v1 file (s0))) (by decide +kernel)
theorem reload_wrong3 : ¬Law { fns with reload := fun W t v i s => reload_ W t v i { s with base := fun d => if d = v.definition then { s.base d with mInit := v.mInit } else s.base d } } := fun q => absurd (congrArg seeO (reload_det q (W0) main v2 file (s0))) (by decide +kernel)
theorem reload_wrong4 : ¬Law { fns with reload := fun W t v i s => match reload_ W t v i s with | some (some m, u) => if (W.num (.addObject m (cs "__file__") m) s).1 < 0 then some (none, u) else some (some m, u) | r => r } := fun q => absurd (congrArg seeO (reload_det q (W0 { fails := [12] }) main v2 file (s0))) (by decide +kernel)
theorem reload_wrong5 : ¬Law { fns with reload := fun W => reload_ { W with num := fun c s => match c with | .addObject _ _ _ => (0, (W.num c s).2) | c => W.num c s } } := fun q => absurd (congrArg seeO (reload_det q (W0 { fails := [12] }) main v2 file (s0))) (by decide +kernel)
theorem reload_wrong6 : ¬Law { fns with reload := fun W t v i s => match reload_ W t v i s with | some (some m, u) => some (some m, (W.num (.setItem (W.modules t.interp s.out) i.name m) u).2) | r => r } := fun q => absurd (congrArg seeO (reload_det q (W0) main v1 file (s0))) (by decide +kernel)
/-! ### import_find_extension(): path and name the other way round; *p_cached only for a success; the message for a verbose above 0 alone; no message -/
theorem find_wrong1 : ¬Law { fns with find := fun W => find_ { W with cacheGet := fun a b => W.cacheGet b a } } := fun q => absurd (congrArg seeO (find_det q (W0) main file (s0))) (by decide +kernel)
theorem find_wrong2 : ¬Law { fns with find := fun W t i s => (find_ W t i s).map fun r => if r.1.1 = none then ((none, none), r.2) else r } := fun q => absurd (congrArg seeO (find_det q (W0 { fails := [11] }) main file (s0))) (by decide +kernel)
theorem find_wrong3 : ¬Law { fns with find := fun W => find_ { W with verbose := fun i s => max 0 (W.verbose i s) } } := fun q => absurd (congrArg seeO (find_det q (W0 { verbose := -1 }) main file (s0))) (by decide +kernel)
theorem find_wrong4 : ¬Law { fns with find := fun W => find_ { W with verbose := fun _ _ => 0 } } := fun q => absurd (congrArg seeO (find_det q (W0 { verbose := 1 }) main file (s0))) (by decide +kernel)
/-! ### import_run_modexport(): an exception beside the slots is a failure; an exception of the hook is replaced; the token of a module is replaced; the two texts the other way round -/
theorem modexport_wrong1 : ¬Law { fns with modexport := fun W x i sp s => let e := W.export' x s; if e.1 ≠ none ∧ e.2.cur ≠ none then (none, W.eff (.format .systemError (cs "module export hook for module %R raised unreported exception") i.name) e.2) else modexport_ W x i sp s } := fun q => absurd (congrArg see (modexport_det q (W0) 71 file 10 (s0 main (some 78)))) (by decide +kernel)
theorem modexport_wrong2 : ¬Law { fns with modexport := fun W x i sp s => let e := W.export' x s; if e.1 = none then (none, W.eff (.format .systemError (cs "module export hook for module %R failed without setting an exception") i.name) e.2) else modexport_ W x i sp s } := fun q => absurd (congrArg see (modexport_det q (W0 { fails := [30] }) 71 file 10 (s0))) (by decide +kernel)
theorem modexport_wrong3 : ¬Law { fns with modexport := fun W => modexport_ { W with hasToken := fun _ _ => false } } := fun q => absurd (congrArg see (modexport_det q (W0 { token := true }) 71 file 10 (s0))) (by decide +kernel)
theorem modexport_wrong4 : ¬Law { fns with modexport := fun W => modexport_ { W with eff := fun c => match c with | .format c _ o => W.eff (.format c (cs "module export hook for module %R raised unreported exception") o) | c => W.eff c } } := fun q => absurd (congrArg see (modexport_det q (W0 { quiet := [30] }) 71 file 10 (s0))) (by decide +kernel)
/-! ### import_run_extension(): no switch; the exception of the init function gets to the other interpreter as it is; the filename is not copied; its module is used in the other interpreter; a cache without room is a failure; the modules of the last argument; a multi-phase module is made in the main interpreter; the name for the errors is the whole one -/
theorem run_wrong1 : ¬Law { fns with run := fun W t => run_ { W with main := t.interp } t } := fun q => absurd (congrArg seeO (run_det q (W0) sub 72 file 10 59 (s0 sub))) (by decide +kernel)
theorem run_wrong2 : ¬Law { fns with run := fun W => run_ { W with eff := fun c s => match c with | .error _ _ => s | c => W.eff c s } } := fun q => absurd (congrArg seeO (run_det q (W0 { ran := .failed (1, none) }) sub 72 file 10 59 (s0 sub))) (by decide +kernel)
theorem run_wrong3 : ¬Law { fns with run := fun W => run_ { W with call := fun c s => match c with | .copy x => (some x, s) | c => W.call c s } } := fun q => absurd (congrArg seeO (run_det q (W0) sub 72 file 10 59 (s0 sub))) (by decide +kernel)
theorem run_wrong4 : ¬Law { fns with run := fun W t p i sp m s => (run_ W t p i sp m s).map fun r => (if r.1 = none then none else match (W.runInit p i s).1 with | .single x _ => some x | _ => r.1, r.2) } := fun q => absurd (congrArg seeO (run_det q (W0) sub 72 file 10 59 (s0 sub))) (by decide +kernel)
theorem run_wrong5 : ¬Law { fns with run := fun W t p i sp m s => match run_ W t p i sp m s with | none => some (none, s) | r => r } := fun q => absurd (congrArg seeO (run_det q (W0 { fails := [33] }) main 72 file 10 59 (s0))) (by decide +kernel)
theorem run_wrong6 : ¬Law { fns with run := fun W t p i sp m s => run_ { W with modules := fun _ _ => m } t p i sp m s } := fun q => absurd (congrArg seeO (run_det q (W0) main 72 file 10 59 (s0))) (by decide +kernel)
theorem run_wrong7 : ¬Law { fns with run := fun W t p i sp m s => match switchTo_ W t s with
    | (none, s) => some (none, s)
    | (some n, u) => match W.runInit p i u with
      | (.multi d, u) => let r := W.call (.fromDef d sp) u; some (r.1, if n.id ≠ t.id then switchBack_ W t n none r.2 else r.2)
      | _ => run_ W t p i sp m s } := fun q => absurd (congrArg seeO (run_det q (W0 { ran := .multi 3 }) sub 72 file 10 59 (s0 sub))) (by decide +kernel)
theorem run_wrong8 : ¬Law { fns with run := fun W t p i => run_ W t p { i with nameEncoded := i.name } } := fun q => absurd (congrArg seeO (run_det q (W0) main 72 file 10 59 (s0))) (by decide +kernel)
/-! ### clear_singlephase_extension(): the value goes in this interpreter; m_index of the definition stays; an index that is not there is cleared too; an exception of the look is no failure -/
theorem clearSingle_wrong1 : ¬Law { fns with clearSingle := fun W i n p s => clearSingle_ { W with main := s.thread.interp } i n p s } := fun q => absurd (congrArg see (clearSingle_det q (W0) 1 21 41 (s0 sub))) (by decide +kernel)
theorem clearSingle_wrong2 : ¬Law { fns with clearSingle := fun W i n p s => let r := clearSingle_ W i n p s; (r.1, { r.2 with base := fun d => { r.2.base d with mIndex := (s.base d).mIndex } }) } := fun q => absurd (congrArg see (clearSingle_det q (W0) 0 21 41 (s0))) (by decide +kernel)
theorem clearSingle_wrong3 : ¬Law { fns with clearSingle := fun W => clearSingle_ { W with indexOk := fun _ _ _ => true } } := fun q => absurd (congrArg see (clearSingle_det q (W0 { short := true }) 0 21 41 (s0))) (by decide +kernel)
theorem clearSingle_wrong4 : ¬Law { fns with clearSingle := fun W i n p s => match W.cacheGet p n s with | (none, s) => (0, s) | _ => clearSingle_ W i n p s } := fun q => absurd (congrArg see (clearSingle_det q (W0 { fails := [32] }) 0 21 41 (s0))) (by decide +kernel)
/-! ### _PyImport_ClearExtension(): the main interpreter; the name and the filename the other way round; a failure is not seen -/
theorem clearExtension_wrong1 : ¬Law { fns with clearExtension := fun W => clearSingle_ W W.main } := fun q => absurd (congrArg see (clearExtension_det q (W0) 21 41 (s0 sub))) (by decide +kernel)
theorem clearExtension_wrong2 : ¬Law { fns with clearExtension := fun W n f => clearExtension_ W f n } := fun q => absurd (congrArg see (clearExtension_det q (W0) 21 41 (s0))) (by decide +kernel)
theorem clearExtension_wrong3 : ¬Law { fns with clearExtension := fun W n f s => (0, (clearExtension_ W n f s).2) } := fun q => absurd (congrArg see (clearExtension_det q (W0 { fails := [8] }) 21 41 (s0))) (by decide +kernel)
/-! ### _PyImport_FixupBuiltin(): the cache is not asked first; the origin is that of a built-in module; a cache without room is no failure; a module without definition is none; the module is stored as its dict -/
theorem fixup_wrong1 : ¬Law { fns with fixup := fun W => fixup_ { W with cacheGet := fun _ _ s => (none, s) } } := fun q => absurd (congrArg seeO (fixup_det q (W0) main 31 [115] (some 50) (s0))) (by decide +kernel)
theorem fixup_wrong2 : ¬Law { fns with fixup := fun W => fixup_ { W with cacheSet := fun a b d f i m _ => W.cacheSet a b d f i m 2 } } := fun q => absurd (congrArg seeO (fixup_det q (W0 { cache := none }) main 31 [115] (some 50) (s0))) (by decide +kernel)
theorem fixup_wrong3 : ¬Law { fns with fixup := fun W t m n d s => match fixup_ W t m n d s with | some (_, s) => some (0, s) | r => r } := fun q => absurd (congrArg seeO (fixup_det q (W0 { cache := none, fails := [33] }) main 31 [115] (some 50) (s0))) (by decide +kernel)
theorem fixup_wrong4 : ¬Law { fns with fixup := fun W t m n d s => match W.call (.internText n) s with | (some _, s) => if W.defOf m s.out = none then some (0, s) else fixup_ W t m n d s | _ => fixup_ W t m n d s } := fun q => absurd (congrArg seeO (fixup_det q (W0 { defOf := none }) main 31 [115] (some 50) (s0))) (by decide +kernel)
theorem fixup_wrong5 : ¬Law { fns with fixup := fun W t mod => fixup_ { W with cacheSet := fun a b d f i _ => W.cacheSet a b d f i (some mod) } t mod } := fun q => absurd (congrArg seeO (fixup_det q (W0 { cache := none }) main 31 [115] (some 50) (s0))) (by decide +kernel)
end PyLean.CoreLibs.Irx.Wrong
