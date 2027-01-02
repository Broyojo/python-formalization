import PyLean.CoreLibs.Tst.Proofs

/-! Wrong functions that the laws for the start and the end of threads refute. -/

namespace PyLean.CoreLibs.Tst
open Thn (Mem Handle)
set_option maxRecDepth 20000

/-- A world that writes down the calls and answers each in the same way -/
abbrev L := List Call
def w (ans : Call → Int) (flags : Nat := 1024) (parsed : Option (Obj × Option Obj × Option Int) := some (20, none, none)) (bytes : List Nat := [97, 98]) (rc : Int := 0) : World L where
  int c m := (ans c, { m with rest := c :: m.rest })
  start _ m := ((rc, 77, 78), m)
  parse m := (parsed, m)
  getName m := ((rc, bytes), m)
  encode o enc err m := (if o = 0 then none else some (70, bytes), { m with rest := .unraisable (enc ++ err) o :: m.rest })
  flags _ := flags
  encoding _ := "utf-8"
/-- No call fails -/
def good : Call → Int
  | .handle (.calloc) | .handle (.alloc) | .handle (.ofNat _) => 901 | .handle .myIdent => 50 | .mallocBoot | .callable _ | .isTuple _ | .isDict _ | .isInt _ | .isHandle _ => 1
  | .newThread _ => 800 | .call .. => 51 | .emptyTuple => 60 | .newBytes _ => 62 | .asULL _ => 7 | .identOf i => if i = 2 then 50 else i | .getDict _ => 70 | .float _ => 80 | .typeFromSpec _ | .newStruct _ | .typeFromModule .. => 31 | _ => 0
def W0 := w good
/-- This call has another answer -/
def but (c : Call) (n : Int) (flags : Nat := 1024) (parsed : Option (Obj × Option Obj × Option Int) := some (20, none, none)) (bytes : List Nat := [97, 98]) : World L := w (fun d => if d = c then n else good d) flags parsed bytes
def raisesIn (c : Call) : World L := w fun d => if d = .call 20 21 22 then 0 else if d = c then 1 else good d
def parsing (p : Option (Obj × Option Obj × Option Int)) := w good 1024 p
def noThread := w good 1024 (some (20, none, none)) [] 11
def named (b : List Nat) := w good 1024 none b
def b0 : Boot := ⟨800, 20, 21, 22⟩
def h1 : Handle := ⟨0, 0, false, 1, 0, false, false, 2⟩
def m1 : Mem L := ⟨h1, [1, 2, 3], [2, 3], []⟩
def m2 : Mem L := { m1 with h := { h1 with state := 2 } }
def mr : Mem L := { m1 with h := { h1 with state := 3, refs := 1 }, shutdown := [1, 2] }
def ms (l : List Nat) : Mem L := { m1 with shutdown := l }
/-- Each call is replaced by another, is left out with this answer, or is done while its answer is not looked at. -/
def alter {S : Type} (W : World S) (g : Call → Call) : World S := { W with int := fun c m => W.int (g c) m }
def without {S : Type} (W : World S) (p : Call → Bool) (n : Int := 0) : World S := { W with int := fun c m => if p c then (n, m) else W.int c m }
def deaf {S : Type} (W : World S) (p : Call → Bool) (n : Int := 0) : World S := { W with int := fun c m => if p c then (n, (W.int c m).2) else W.int c m }
def isRaise : Call → Bool | .handle (.raise ..) => true | _ => false
abbrev F0 : Fns L := fns
theorem shutdown_not {F : Fns L} (q : Law F) (W : World L) (m : Mem L) {a b : Int × Mem L} (h : F.shutdown W 4 9 m = some a) (h' : F0.shutdown W 4 9 m = some b) : a = b := by
  have det : ∀ {mine m} {a b : Int × Mem L}, Drained W mine m a → Drained W mine m b → a = b := by
    intro mine m a b x
    induction x with
    | over e => intro y; cases y with
      | over e' => rw [e] at e'; cases e'; rfl
      | broken e' => rw [e] at e'; cases e'
      | again e' => rw [e] at e'; cases e'
    | broken e g => intro y; cases y with
      | over e' => rw [e] at e'; cases e'
      | broken e' => rw [e] at e'; cases e'; rfl
      | again e' g' => rw [e] at e'; cases e'; omega
    | again e g _ ih => intro y; cases y with
      | over e' => rw [e] at e'; cases e'
      | broken e' g' => rw [e] at e'; cases e'; omega
      | again e' _ y => rw [e] at e'; cases e'; exact ih y
  exact det ((q.shutdown W 9 m a).1 ⟨4, h⟩) ((law.shutdown W 9 m b).1 ⟨4, h'⟩)
/-- For the functions of the module -/
abbrev T := St (List Call)
def types : Types := ⟨10, 11, 12, 13, 14, 15⟩
def ws (ans : Call → Int) : World T where
  int c m := (ans c, { m with rest := ⟨m.rest.t, c :: m.rest.rest⟩ })
  start _ m := ((0, 77, 78), m)
  parse m := (none, m)
  getName m := ((0, []), m)
  encode _ _ _ m := (none, m)
  flags _ := 1024
  encoding _ := "utf-8"
def S0 := ws good
def sbut (c : Call) (n : Int) := ws fun d => if d = c then n else good d
def e0 : Mem T := ⟨h1, [1, 2, 3], [2, 3], ⟨types, []⟩⟩
def en : Mem T := { e0 with rest := ⟨⟨0, 11, 0, 13, 14, 15⟩, []⟩ }

instance (W : World L) (d : Int) (me : Nat) (m : Mem L) : Decidable (Fresh W d me m) := inferInstanceAs (Decidable (_ → _))
instance (W : World L) (o : Obj) (me : Nat) (m : Mem L) : Decidable (JoinableFresh W o me m) := by unfold JoinableFresh; split <;> infer_instance
/-- The shutdown where a wait has this answer and takes the handle from the list -/
def wj (r : Int) : World L := { W0 with int := fun c m => match c with | .joinOf i _ => (r, { m with shutdown := m.shutdown.filter (· ≠ i), rest := c :: m.rest }) | _ => W0.int c m }
theorem shutdown_same {F : Fns L} (q : Law F) (W : World L) (m : Mem L) (h : (F.shutdown W 4 9 m).isSome = true ∧ (F0.shutdown W 4 9 m).isSome = true) : F.shutdown W 4 9 m = F0.shutdown W 4 9 m := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h.1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h.2
  rw [ha, hb, shutdown_not q W m ha hb]

theorem bootFree_wrong1 : ¬ Law { F0 with bootFree := fun W b me d m => Tst.bootFree W b me 1 m } := fun q => absurd (q.bootFree W0 b0 1 0 mr) (by decide +kernel)
theorem bootFree_wrong2 : ¬ Law { F0 with bootFree := fun W b me d m => Tst.bootFree W b me 0 m } := fun q => absurd (q.bootFree W0 b0 1 1 mr) (by decide +kernel)
theorem bootFree_wrong3 : ¬ Law { F0 with bootFree := fun W b me d m => W.act .freeBoot (Thn.decref W.thn me (W.act (.decref b.kwargs) (W.act (.decref b.args) (W.act (.decref b.func) m)))) } := fun q => absurd (q.bootFree W0 ⟨800, 20, 21, 0⟩ 1 1 mr) (by decide +kernel)
theorem bootFree_wrong4 : ¬ Law { F0 with bootFree := fun W b me d m => Tst.bootFree (without W fun c => c = .freeBoot) b me d m } := fun q => absurd (q.bootFree W0 b0 1 1 mr) (by decide +kernel)
theorem bootFree_wrong5 : ¬ Law { F0 with bootFree := fun W b me d m => Thn.decref W.thn me (Tst.bootFree W b me d m) } := fun q => absurd (q.bootFree W0 b0 1 1 mr) (by decide +kernel)
theorem run_wrong1 : ¬ Law { F0 with run := fun W b me m => threadRun (without W fun c => c = .waitReady) b me m } := fun q => absurd (q.run W0 b0 1 mr) (by decide +kernel)
theorem run_wrong2 : ¬ Law { F0 with run := fun W b me m => threadRun (deaf W fun c => c = .mustExit b.ts) b me m } := fun q => absurd (q.run (but (.mustExit 800) 1) b0 1 mr) (by decide +kernel)
theorem run_wrong3 : ¬ Law { F0 with run := fun W b me m => threadRun (deaf W fun c => c = .matches "SystemExit") b me m } := fun q => absurd (q.run (raisesIn (.matches "SystemExit")) b0 1 mr) (by decide +kernel)
theorem run_wrong4 : ¬ Law { F0 with run := fun W b me m => threadRun (deaf W (fun c => c = .matches "SystemExit") 1) b me m } := fun q => absurd (q.run (raisesIn .clear) b0 1 mr) (by decide +kernel)
theorem run_wrong5 : ¬ Law { F0 with run := fun W b me m => threadRun (without W fun c => c = .count (-1)) b me m } := fun q => absurd (q.run W0 b0 1 mr) (by decide +kernel)
theorem run_wrong6 : ¬ Law { F0 with run := fun W b me m => threadRun W { b with kwargs := 0 } me m } := fun q => absurd (q.run W0 b0 1 mr) (by decide +kernel)
theorem run_wrong7 : ¬ Law { F0 with run := fun W b me m => (let m := threadRun W b me m; { m with shutdown := [1, 2] }) } := fun q => absurd (q.run W0 b0 1 { mr with h := { mr.h with refs := 2 } }) (by decide +kernel)
theorem run_wrong8 : ¬ Law { F0 with run := fun W b me m => threadRun (alter W fun c => match c with | .unraisable t _ => .unraisable t b.args | c => c) b me m } := fun q => absurd (q.run (raisesIn .clear) b0 1 mr) (by decide +kernel)
theorem run_wrong9 : ¬ Law { F0 with run := fun W b me m => threadRun (alter W fun c => match c with | .deleteCurrent t => .deleteThread t | c => c) b me m } := fun q => absurd (q.run W0 b0 1 mr) (by decide +kernel)
theorem force_wrong1 : ¬ Law { F0 with force := fun W m => (0, Thn.setState W.thn 4 m) } := fun q => absurd (q.force W0 mr) (by decide +kernel)
theorem force_wrong2 : ¬ Law { F0 with force := fun W m => (0, Thn.notify W.thn (Thn.setState W.thn 4 m)) } := fun q => absurd (q.force W0 mr) (by decide +kernel)
theorem force_wrong3 : ¬ Law { F0 with force := fun W m => (0, Thn.setState W.thn 1 (Thn.notify W.thn m)) } := fun q => absurd (q.force W0 mr) (by decide +kernel)
theorem start_wrong1 : ¬ Law { F0 with start := fun W f a k d me m => handleStart W f a k d me { m with h := { m.h with state := 1 } } } := fun q => absurd (q.start W0 20 21 22 1 1 mr) (by decide +kernel)
theorem start_wrong2 : ¬ Law { F0 with start := fun W f a k d me m => handleStart (without W fun c => c = .handle .noMemory) f a k d me m } := fun q => absurd (q.start (but .mallocBoot 0) 20 21 22 1 1 m1) (by decide +kernel)
theorem start_wrong3 : ¬ Law { F0 with start := fun W f a k d me m => handleStart (deaf W (fun c => c = .occurred) 1) f a k d me m } := fun q => absurd (q.start (but (.newThread 6) 0) 20 21 22 1 1 m1) (by decide +kernel)
theorem start_wrong4 : ¬ Law { F0 with start := fun W f a k d me m => handleStart (without W fun c => c = .freeBoot) f a k d me m } := fun q => absurd (q.start (but (.newThread 6) 0) 20 21 22 1 1 m1) (by decide +kernel)
theorem start_wrong5 : ¬ Law { F0 with start := fun W f a k d me m => handleStart W f a k 1 me m } := fun q => absurd (q.start W0 20 21 22 0 1 m1) (by decide +kernel)
theorem start_wrong6 : ¬ Law { F0 with start := fun W f a k d me m => handleStart { W with start := fun b m => (((W.start b m).1.1, (W.start b m).1.2.2, (W.start b m).1.2.1), (W.start b m).2) } f a k d me m } := fun q => absurd (q.start W0 20 21 22 1 1 m1) (by decide +kernel)
theorem start_wrong7 : ¬ Law { F0 with start := fun W f a k d me m => handleStart { W with start := fun b m => ((0, (W.start b m).1.2), (W.start b m).2) } f a k d me m } := fun q => absurd (q.start noThread 20 21 22 1 1 m1) (by decide +kernel)
theorem start_wrong8 : ¬ Law { F0 with start := fun W f a k d me m => (let m := handleStart W f a k d me m; (m.1, { m.2 with h := { m.2.h with state := 1 } })) } := fun q => absurd (q.start noThread 20 21 22 1 1 m1) (by decide +kernel)
theorem start_wrong9 : ¬ Law { F0 with start := fun W f a k d me m => handleStart (alter W fun c => match c with | .handle (.raise c _) => .handle (.raise c "can't start thread") | c => c) f a k d me m } := fun q => absurd (q.start noThread 20 21 22 1 1 m1) (by decide +kernel)
theorem start_wrong10 : ¬ Law { F0 with start := fun W f a k d me m => handleStart (without W fun c => c = .ready) f a k d me m } := fun q => absurd (q.start W0 20 21 22 1 1 m1) (by decide +kernel)
theorem start_wrong11 : ¬ Law { F0 with start := fun W f a k d me m => handleStart (without W fun c => c = .incref f) f a k d me m } := fun q => absurd (q.start W0 20 21 22 1 1 m1) (by decide +kernel)
theorem startNew_wrong1 : ¬ Law { F0 with startNew := fun W mod l me m => Tst.startNew (alter W fun c => match c with | .audit e f _ => .audit e f [20, 21, 0] | c => c) mod l me m } := fun q => absurd (q.startNew W0 9 [20, 21] 1 m1) (by decide +kernel)
theorem startNew_wrong2 : ¬ Law { F0 with startNew := fun W mod l me m => Tst.startNew W mod (l ++ [21]) me m } := fun q => absurd (q.startNew W0 9 [20] 1 m1) (by decide +kernel)
theorem startNew_wrong3 : ¬ Law { F0 with startNew := fun W mod l me m => Tst.startNew W mod (l.take 3) me m } := fun q => absurd (q.startNew W0 9 [20, 21, 22, 23] 1 m1) (by decide +kernel)
theorem startNew_wrong4 : ¬ Law { F0 with startNew := fun W mod l me m => Tst.startNew (deaf W (fun c => c = .callable 20) 1) mod l me m } := fun q => absurd (q.startNew (but (.callable 20) 0) 9 [20, 21] 1 m1) (by decide +kernel)
theorem startNew_wrong5 : ¬ Law { F0 with startNew := fun W mod l me m => Tst.startNew (deaf W (fun c => c = .isTuple 21) 1) mod l me m } := fun q => absurd (q.startNew (but (.isTuple 21) 0) 9 [20, 21] 1 m1) (by decide +kernel)
theorem startNew_wrong6 : ¬ Law { F0 with startNew := fun W mod l me m => Tst.startNew (deaf W (fun c => c = .isDict 22) 1) mod l me m } := fun q => absurd (q.startNew (but (.isDict 22) 0) 9 [20, 21, 22] 1 m1) (by decide +kernel)
theorem startNew_wrong7 : ¬ Law { F0 with startNew := fun W mod l me m => Tst.startNew (deaf W fun c => match c with | .audit .. => true | _ => false) mod l me m } := fun q => absurd (q.startNew (but (.audit "_thread.start_new_thread" "OOO" [20, 21, 1]) (-1)) 9 [20, 21] 1 m1) (by decide +kernel)
theorem startNew_wrong8 : ¬ Law { F0 with startNew := fun W mod l me m => Tst.startNew W mod (l.take 2) me m } := fun q => absurd (q.startNew W0 9 [20, 21, 22] 1 m1) (by decide +kernel)
theorem startNew_wrong9 : ¬ Law { F0 with startNew := fun W mod l me m => (1, (Tst.startNew W mod l me m).2) } := fun q => absurd (q.startNew W0 9 [20, 21] 1 m1) (by decide +kernel)
theorem startNew_wrong10 : ¬ Law { F0 with startNew := fun W mod l me m => (let r := Tst.startNew W mod l me m; (r.1, { r.2 with shutdown := r.2.shutdown ++ [me] })) } := fun q => absurd (q.startNew W0 9 [20, 21] 1 m1) (by decide +kernel)
theorem make_wrong1 : ¬ Law { F0 with make := fun W mod o me m => makeHandle (deaf W (fun c => c = .isInt 20) 1) mod o me m } := fun q => absurd (q.make (but (.isInt 20) 0) 9 20 1 m1) (by decide +kernel)
theorem make_wrong2 : ¬ Law { F0 with make := fun W mod o me m => makeHandle (deaf W fun c => c = .occurred) mod o me m } := fun q => absurd (q.make (but .occurred 1) 9 20 1 m1) (by decide +kernel)
theorem make_wrong3 : ¬ Law { F0 with make := fun W mod o me m => (let r := makeHandle W mod o me m; (r.1, { r.2 with h := { r.2.h with state := 1 } })) } := fun q => absurd (q.make W0 9 20 1 m1) (by decide +kernel)
theorem make_wrong4 : ¬ Law { F0 with make := fun W mod o me m => (let r := makeHandle W mod o me m; (r.1, { r.2 with h := { r.2.h with ident := 50 } })) } := fun q => absurd (q.make W0 9 20 1 m1) (by decide +kernel)
theorem make_wrong5 : ¬ Law { F0 with make := fun W mod o me m => (let r := makeHandle W mod o me m; (r.1, { r.2 with h := { r.2.h with hasOs := true } })) } := fun q => absurd (q.make W0 9 20 1 m1) (by decide +kernel)
theorem make_wrong6 : ¬ Law { F0 with make := fun W mod o me m => (1, (makeHandle W mod o me m).2) } := fun q => absurd (q.make (but (.handle .alloc) 0) 9 20 1 m1) (by decide +kernel)
theorem getName_wrong1 : ¬ Law { F0 with getName := fun W m => Tst.getName { W with getName := fun m => ((0, (W.getName m).1.2), (W.getName m).2) } m } := fun q => absurd (q.getName noThread m1) (by decide +kernel)
theorem getName_wrong2 : ¬ Law { F0 with getName := fun W m => (1, (W.getName m).2) } := fun q => absurd (q.getName W0 m1) (by decide +kernel)
theorem getName_wrong3 : ¬ Law { F0 with getName := fun W m => W.int (.fromErrno 0) (W.getName m).2 } := fun q => absurd (q.getName noThread m1) (by decide +kernel)
theorem getName_wrong4 : ¬ Law { F0 with getName := fun W m => W.int (.decodeFs ((W.getName m).1.2.map (· % 128))) (W.getName m).2 } := fun q => absurd (q.getName (named [97, 200]) m1) (by decide +kernel)
theorem setName_wrong1 : ¬ Law { F0 with setName := fun W o m => Tst.setName { W with encode := fun o a b m => ((W.encode o a b m).1.map fun r => (r.1, r.2.take 15), (W.encode o a b m).2) } o m } := fun q => absurd (q.setName (named (List.replicate 20 97)) 20 m1) (by decide +kernel)
theorem setName_wrong2 : ¬ Law { F0 with setName := fun W o m => Tst.setName { W with encode := fun o a b m => ((W.encode o a b m).1.map fun r => (r.1, r.2.take 14), (W.encode o a b m).2) } o m } := fun q => absurd (q.setName (named (List.replicate 16 97)) 20 m1) (by decide +kernel)
theorem setName_wrong3 : ¬ Law { F0 with setName := fun W o m => Tst.setName { W with encode := fun o a _ m => W.encode o a "strict" m } o m } := fun q => absurd (q.setName (named [97]) 20 m1) (by decide +kernel)
theorem setName_wrong4 : ¬ Law { F0 with setName := fun W o m => Tst.setName { W with encode := fun o _ b m => W.encode o "ascii" b m } o m } := fun q => absurd (q.setName (named [97]) 20 m1) (by decide +kernel)
theorem setName_wrong5 : ¬ Law { F0 with setName := fun W o m => Tst.setName (alter W fun c => match c with | .setName _ => .setName [97, 0, 98] | c => c) o m } := fun q => absurd (q.setName (named [97, 0, 98]) 20 m1) (by decide +kernel)
theorem setName_wrong6 : ¬ Law { F0 with setName := fun W o m => Tst.setName (deaf W fun c => match c with | .setName _ => true | _ => false) o m } := fun q => absurd (q.setName (but (.setName [97, 98]) 22) 20 m1) (by decide +kernel)
theorem setName_wrong7 : ¬ Law { F0 with setName := fun W o m => (1, (Tst.setName W o m).2) } := fun q => absurd (q.setName (named []) 0 m1) (by decide +kernel)
theorem setName_wrong8 : ¬ Law { F0 with setName := fun W o m => Tst.setName (deaf W (fun c => match c with | .newBytes _ => true | _ => false) 62) o m } := fun q => absurd (q.setName (but (.newBytes (List.replicate 15 97)) 0 1024 none (List.replicate 20 97)) 20 m1) (by decide +kernel)
theorem exec_wrong1 : ¬ Law { F0 with exec := fun W mod m => (let r := Tst.exec W mod m; (r.1, { r.2 with shutdown := [2] })) } := fun q => absurd (q.exec S0 9 e0) (by decide +kernel)
theorem exec_wrong2 : ¬ Law { F0 with exec := fun W mod m => Tst.exec (deaf W (fun c => c = .typeFromModule 9 "_thread.RLock") 31) mod m } := fun q => absurd (q.exec (sbut (.typeFromModule 9 "_thread.RLock") 0) 9 e0) (by decide +kernel)
theorem exec_wrong3 : ¬ Law { F0 with exec := fun W mod m => Tst.exec (alter W fun c => match c with | .dictSet d "error" _ => .dictSet d "error" 4 | c => c) mod m } := fun q => absurd (q.exec S0 9 e0) (by decide +kernel)
theorem exec_wrong4 : ¬ Law { F0 with exec := fun W mod m => Tst.exec (alter W fun c => match c with | .addInt m n _ => .addInt m n 16 | c => c) mod m } := fun q => absurd (q.exec S0 9 e0) (by decide +kernel)
theorem exec_wrong5 : ¬ Law { F0 with exec := fun W mod m => Tst.exec (alter W fun c => match c with | .float _ => .float (Binary64.F64.ofInt 9223372037) | c => c) mod m } := fun q => absurd (q.exec S0 9 e0) (by decide +kernel)
theorem exec_wrong6 : ¬ Law { F0 with exec := fun W mod m => Tst.exec (without W fun c => match c with | .dictSet _ "LockType" _ => true | _ => false) mod m } := fun q => absurd (q.exec S0 9 e0) (by decide +kernel)
theorem exec_wrong7 : ¬ Law { F0 with exec := fun W mod m => (0, (Tst.exec W mod m).2) } := fun q => absurd (q.exec (sbut (.addInt 9 "_NAME_MAXLEN" 15) (-1)) 9 e0) (by decide +kernel)
theorem exec_wrong8 : ¬ Law { F0 with exec := fun W mod m => (let r := Tst.exec W mod m; (r.1, { r.2 with rest := ⟨{ r.2.rest.t with localDummy := 0 }, r.2.rest.rest⟩ })) } := fun q => absurd (q.exec S0 9 e0) (by decide +kernel)
theorem clear_wrong1 : ¬ Law { F0 with clear := fun W mod m => (0, clearOne W (·.lock) (fun t => { t with lock := 0 }) (W.act (.moduleState mod) m)) } := fun q => absurd (q.clear S0 9 e0) (by decide +kernel)
theorem clear_wrong2 : ¬ Law { F0 with clear := fun W mod m => (let r := Tst.clear W mod m; (r.1, { r.2 with shutdown := m.shutdown })) } := fun q => absurd (q.clear S0 9 e0) (by decide +kernel)
theorem clear_wrong3 : ¬ Law { F0 with clear := fun W mod m => (let r := Tst.clear W mod m; (r.1, { r.2 with rest := ⟨m.rest.t, r.2.rest.rest⟩ })) } := fun q => absurd (q.clear S0 9 e0) (by decide +kernel)
theorem clear_wrong4 : ¬ Law { F0 with clear := fun W mod m => (let r := Tst.clear W mod (W.act (.decref 0) m); r) } := fun q => absurd (q.clear S0 9 en) (by decide +kernel)
theorem clear_wrong5 : ¬ Law { F0 with clear := fun W mod m => (1, (Tst.clear W mod m).2) } := fun q => absurd (q.clear S0 9 e0) (by decide +kernel)
theorem free_wrong1 : ¬ Law { F0 with free := fun W mod m => m } := fun q => absurd (q.free S0 9 e0) (by decide +kernel)
theorem free_wrong2 : ¬ Law { F0 with free := fun W mod m => (let r := (Tst.clear W mod m).2; { r with shutdown := m.shutdown }) } := fun q => absurd (q.free S0 9 e0) (by decide +kernel)
theorem free_wrong3 : ¬ Law { F0 with free := fun W mod m => (Tst.clear W 1 m).2 } := fun q => absurd (q.free S0 9 e0) (by decide +kernel)
theorem init_wrong1 : ¬ Law { F0 with init := fun W m => W.int (.moduleDef "thread") m } := fun q => absurd (q.init W0 m1) (by decide +kernel)
theorem init_wrong2 : ¬ Law { F0 with init := fun W m => (0, m) } := fun q => absurd (q.init W0 m1) (by decide +kernel)
theorem init_wrong3 : ¬ Law { F0 with init := fun W m => (1, (W.int (.moduleDef "_thread") m).2) } := fun q => absurd (q.init W0 m1) (by decide +kernel)
theorem doStart_wrong1 : ¬ Law { F0 with doStart := fun W f a k d me m => Tst.doStart { W with flags := fun _ => 1024 } f a k d me m } := fun q => absurd (q.doStart (w good 0) 20 21 22 1 1 m1 (by decide +kernel)) (by decide +kernel)
theorem doStart_wrong2 : ¬ Law { F0 with doStart := fun W f a k d me m => Tst.doStart (deaf W fun c => c = .interpFinalizing) f a k d me m } := fun q => absurd (q.doStart (but .interpFinalizing 1) 20 21 22 1 1 m1 (by decide +kernel)) (by decide +kernel)
theorem doStart_wrong3 : ¬ Law { F0 with doStart := fun W f a k d me m => (let r := Tst.doStart W f a k d me m; (r.1, { r.2 with shutdown := m.shutdown })) } := fun q => absurd (q.doStart W0 20 21 22 0 1 m1 (by decide +kernel)) (by decide +kernel)
theorem doStart_wrong4 : ¬ Law { F0 with doStart := fun W f a k d me m => (let r := Tst.doStart W f a k d me m; (r.1, { r.2 with shutdown := m.shutdown ++ [me] })) } := fun q => absurd (q.doStart noThread 20 21 22 0 1 m1 (by decide +kernel)) (by decide +kernel)
theorem doStart_wrong5 : ¬ Law { F0 with doStart := fun W f a k d me m => (let r := Tst.doStart W f a k d me m; (r.1, { r.2 with shutdown := m.shutdown ++ [me] })) } := fun q => absurd (q.doStart W0 20 21 22 1 1 m1 (by decide +kernel)) (by decide +kernel)
theorem doStart_wrong6 : ¬ Law { F0 with doStart := fun W f a k d me m => Tst.doStart (alter W fun c => match c with | .handle (.raise "PythonFinalizationError" t) => .handle (.raise "RuntimeError" t) | c => c) f a k d me m } := fun q => absurd (q.doStart (but .interpFinalizing 1) 20 21 22 1 1 m1 (by decide +kernel)) (by decide +kernel)
theorem joinable_wrong1 : ¬ Law { F0 with joinable := fun W mod me m => (1, (startJoinable W mod me m).2) } := fun q => absurd (q.joinable (parsing none) 9 1 m1 (by decide +kernel)) (by decide +kernel)
theorem joinable_wrong2 : ¬ Law { F0 with joinable := fun W mod me m => startJoinable (deaf W (fun c => c = .callable 20) 1) mod me m } := fun q => absurd (q.joinable (but (.callable 20) 0) 9 1 m1 (by decide +kernel)) (by decide +kernel)
theorem joinable_wrong3 : ¬ Law { F0 with joinable := fun W mod me m => startJoinable (deaf W (fun c => c = .isHandle 30) 1) mod me m } := fun q => absurd (q.joinable (but (.isHandle 30) 0 1024 (some (20, some 30, none))) 9 1 m1 (by decide +kernel)) (by decide +kernel)
theorem joinable_wrong4 : ¬ Law { F0 with joinable := fun W mod me m => startJoinable (deaf W fun c => match c with | .audit .. => true | _ => false) mod me m } := fun q => absurd (q.joinable (but (.audit "_thread.start_joinable_thread" "OiO" [20, 1, 1]) (-1)) 9 1 m1 (by decide +kernel)) (by decide +kernel)
theorem joinable_wrong5 : ¬ Law { F0 with joinable := fun W mod me m => startJoinable { W with parse := fun m => ((W.parse m).1.map fun p => (p.1, p.2.1, some (p.2.2.getD 0)), (W.parse m).2) } mod me m } := fun q => absurd (q.joinable W0 9 1 m1 (by decide +kernel)) (by decide +kernel)
theorem joinable_wrong6 : ¬ Law { F0 with joinable := fun W mod me m => startJoinable (without W fun c => c = .decref 60) mod me m } := fun q => absurd (q.joinable W0 9 1 m1 (by decide +kernel)) (by decide +kernel)
theorem joinable_wrong7 : ¬ Law { F0 with joinable := fun W mod me m => startJoinable (without W fun c => c = .incref 30) mod me m } := fun q => absurd (q.joinable (parsing (some (20, some 30, some 0))) 9 1 m1 (by decide +kernel)) (by decide +kernel)
theorem joinable_wrong8 : ¬ Law { F0 with joinable := fun W mod me m => (901, (startJoinable W mod me m).2) } := fun q => absurd (q.joinable noThread 9 1 m1 (by decide +kernel)) (by decide +kernel)
theorem joinable_wrong9 : ¬ Law { F0 with joinable := fun W mod me m => startJoinable { W with parse := fun m => ((W.parse m).1.map fun p => (p.1, none, p.2.2), (W.parse m).2) } mod me m } := fun q => absurd (q.joinable (parsing (some (20, some 30, none))) 9 1 m1 (by decide +kernel)) (by decide +kernel)
theorem shutdown_wrong1 : ¬ Law { F0 with shutdown := fun W n mod m => Tst.shutdown (deaf W (fun c => match c with | .identOf _ => true | _ => false) 51) n mod m } := fun q => absurd (shutdown_same q (wj 0) (ms [2]) (by decide +kernel)) (by decide +kernel)
theorem shutdown_wrong2 : ¬ Law { F0 with shutdown := fun W n mod m => Tst.shutdown (deaf W fun c => match c with | .joinOf .. => true | _ => false) n mod m } := fun q => absurd (shutdown_same q (wj (-1)) (ms [3]) (by decide +kernel)) (by decide +kernel)
theorem shutdown_wrong3 : ¬ Law { F0 with shutdown := fun W n mod m => Tst.shutdown (alter W fun c => match c with | .joinOf i _ => .joinOf i 0 | c => c) n mod m } := fun q => absurd (shutdown_same q (wj 0) (ms [3]) (by decide +kernel)) (by decide +kernel)
theorem shutdown_wrong4 : ¬ Law { F0 with shutdown := fun W n mod m => Tst.shutdown (without W fun c => match c with | .decrefOf _ => true | _ => false) n mod m } := fun q => absurd (shutdown_same q (wj 0) (ms [3]) (by decide +kernel)) (by decide +kernel)
theorem shutdown_wrong5 : ¬ Law { F0 with shutdown := fun W n mod m => Tst.shutdown W n mod { m with shutdown := m.shutdown.take 1 } } := fun q => absurd (shutdown_same q (wj 0) (ms [3, 4]) (by decide +kernel)) (by decide +kernel)
theorem shutdown_wrong6 : ¬ Law { F0 with shutdown := fun W n mod m => Tst.shutdown (without W fun c => c = .handle .headLock) n mod m } := fun q => absurd (shutdown_same q (wj 0) (ms [3]) (by decide +kernel)) (by decide +kernel)

end PyLean.CoreLibs.Tst
