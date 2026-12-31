import PyLean.CoreLibs.Cvar.Proofs
import PyLean.CoreLibs.Hamt.ObjWrong

/-! Functions that a person could write in the place of those of Python/context.c, and that the laws refuse -/

namespace PyLean.CoreLibs.Cvar

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt

/-- The hamts of Hamt/ObjWrong, contexts, variables, tokens, the thread, the watchers, and a log of what is asked of the outside -/
structure CS where
  os : OS := s0
  ctxs : List (Nat × Ctx Nat)
  vars : List (Nat × Var Nat)
  toks : List (Nat × Tok Nat)
  th : Thread Nat
  watch : List (Nat × Option Nat)
  bits : Nat
  log : List (List Nat) := []
def upd {α : Type} (n : Nat) (x : α) (l : List (Nat × α)) : List (Nat × α) := l.map fun p => if p.1 = n then (n, x) else p
def onOs {α : Type} (f : OS → α × OS) (s : CS) : α × CS := ((f s.os).1, { s with os := (f s.os).2 })
def note (l : List Nat) (s : CS) : CS := { s with log := s.log ++ [l] }
instance : Code String := ⟨fun s => s.toList.map fun c => (c.toNat : Int)⟩
instance : Code (Ctx Nat) := ⟨fun x => code x.vars ++ code x.prev ++ code x.entered⟩
instance : Code (Var Nat) := ⟨fun x => code x.name ++ code x.dflt ++ code x.cached ++ code x.tsid ++ code x.tsver ++ code x.hash⟩
instance : Code (Tok Nat) := ⟨fun x => code x.ctx ++ code x.var ++ code x.old ++ code x.used⟩
instance : Code (Thread Nat) := ⟨fun x => code x.id ++ code x.context ++ code x.ver⟩
instance : Code CS := ⟨fun s => code s.os ++ -31 :: code s.ctxs ++ -32 :: code s.vars ++ -33 :: code s.toks ++ -34 :: code s.th ++ -35 :: code s.watch ++ -36 :: code s.bits ++ -37 :: code s.log⟩
/-- The hash of the string 801 and the address 60 give -1; the name 99 has a hash and a repr() that raise. The watcher 3001 raises, and the call of 3101. -/
def W1 : World Nat Nat CS where
  H := {
    hash := fun k => onOs (W0.hash k)
    eq := fun a b => onOs (W0.eq a b)
    tree := fun o s => W0.tree o s.os
    isHamt := fun o s => W0.isHamt o s.os
    newTree := fun t c => onOs (W0.newTree t c)
    empty := W0.empty
    iter := fun o s => W0.iter o s.os
    isIter := fun o s => W0.isIter o s.os
    putIter := fun o x s => { s with os := W0.putIter o x s.os }
    newIter := fun x => onOs (W0.newIter x)
    pair := fun a b => onOs (W0.pair a b)
    tuple := fun o s => W0.tuple o s.os
    none := W0.none
    notImpl := W0.notImpl
    ofBool := W0.ofBool
    setObject := fun c o => onOs (W0.setObject c o)
    weak := fun o _ => o = 1000
    clearWeak := fun o => note [1, o]
    free := fun o => note [2, o] }
  isCtx := fun o s => (s.ctxs.lookup o).isSome
  isVar := fun o s => (s.vars.lookup o).isSome
  isTok := fun o s => (s.toks.lookup o).isSome
  ctx := fun o s => (s.ctxs.lookup o).getD ⟨none, none, false⟩
  putCtx := fun o x s => { s with ctxs := upd o x s.ctxs }
  newCtx := fun x s => (1100 + s.ctxs.length, { s with ctxs := s.ctxs ++ [(1100 + s.ctxs.length, x)] })
  var := fun o s => (s.vars.lookup o).getD ⟨0, none, none, 0, 0, 0⟩
  putVar := fun o x s => { s with vars := upd o x s.vars }
  memVar := fun s => (5, note [3] s)
  newVar := fun a x s => (a, { s with vars := s.vars ++ [(a, x)] })
  tok := fun o s => (s.toks.lookup o).getD ⟨0, 0, none, false⟩
  putTok := fun o x s => { s with toks := upd o x s.toks }
  newTok := fun x s => (1200 + s.toks.length, { s with toks := s.toks ++ [(1200 + s.toks.length, x)] })
  ts := fun s => s.th
  putTs := fun x s => { s with th := x }
  watcher := fun i s => (s.watch.lookup i).join
  putWatcher := fun i x s => { s with watch := upd i x s.watch }
  bits := fun s => s.bits
  putBits := fun b s => { s with bits := b }
  callback := fun cb n x s => (if cb = 3001 then .error 1 else .ok (), note [7, cb, n, x] s)
  unraisable := fun e m x => note [8, e, m.length, x]
  missing := 901
  isStr := fun o _ => decide (800 ≤ o ∧ o < 900) || o == 99
  repr := fun o s => (if o = 99 then .error 2 else .ok (if o < 10 then "short" else "a long one"), note [9, o] s)
  addr := fun o => o
  hashPtr := fun a => if a = 60 then -802 else a
  fromUtf8 := fun b s => (if b.length = 0 then .error 3 else .ok (if b.length = 1 then 801 else 99), note [4, b.length] s)
  suggest := fun _ k => if k = "defaul" then some "default" else none
  call := fun f a kw s => (if f = 3101 then .error 9 else .ok 42, note (10 :: f :: kw.length :: a) s)
  drop := fun o => note [11, o]
  tokenDict := 900
  setItem := fun d k v s => (.ok (), note [12, d, k.length, v] s)
def W2 : World Nat Nat CS := { W1 with setItem := fun d k v s => (.error 4, note [12, d, k.length, v] s) }
/-- The thread 4 is in the context 1001, which has 1 and 2 as keys, and was entered from 1000. 2 has a cache that counts, that of 3 is of an older switch and that of 4 of another thread; 3 and 4 have no value. The tokens: 1200 is right,
1201 was used, 1202 is of the variable 2, 1203 of the context 1000, 1204 has no old value, 1205 is of 3. -/
def c1 : CS where
  ctxs := [(1000, ⟨some 701, none, false⟩), (1001, ⟨some 704, some 1000, true⟩), (1002, ⟨none, none, false⟩), (1003, ⟨some 702, none, false⟩), (1004, ⟨some 703, none, true⟩)]
  vars := [(1, ⟨801, some 31, none, 0, 0, 5⟩), (2, ⟨801, none, some 77, 4, 9, 6⟩), (3, ⟨99, none, some 78, 4, 8, 7⟩), (4, ⟨801, some 34, some 79, 5, 9, 8⟩)]
  toks := [(1200, ⟨1001, 1, some 10, false⟩), (1201, ⟨1001, 1, some 10, true⟩), (1202, ⟨1001, 2, some 10, false⟩), (1203, ⟨1000, 1, some 10, false⟩), (1204, ⟨1001, 1, none, false⟩), (1205, ⟨1001, 3, none, false⟩)]
  th := ⟨4, some 1001, 9⟩
  watch := [(0, some 3000), (1, some 3001), (2, none), (3, some 3002), (4, none), (5, none), (6, none), (7, none)]
  bits := 15
/-- No context in the thread; and all eight watchers -/
def c2 : CS := { c1 with th := ⟨4, none, 9⟩ }
def c3 : CS := { c1 with watch := (List.range 8).map fun i => (i, some 3000), bits := 255 }
def rdiff {α : Type} [Code α] (p q : L Nat CS α) (n : Nat) (s : CS) : Bool := match p.run n s, q.run n s with | some y, some z => decide (code y ≠ code z) | _, _ => false
theorem noC {α : Type} [Code α] {A : Res Nat CS α → Prop} {p q : L Nat CS α} {s} (h : ∀ y, A y ↔ Gives p s y) (g : ∀ y, A y ↔ Gives q s y) (d : rdiff q p 60 s = true) : False := by
  unfold rdiff at d
  cases hq : q.run 60 s with
  | none => rw [hq] at d; cases d
  | some y => cases hp : p.run 60 s with
    | none => rw [hq, hp] at d; cases d
    | some z =>
      rw [hq, hp] at d
      have := gives_one ⟨60, hp⟩ ((h y).1 ((g y).2 ⟨60, hq⟩))
      subst this; exact absurd rfl (of_decide_eq_true d)
/-- The context with other fields -/
def modCtx (W : World O E S) (c : O) (f : Ctx O → Ctx O) : L E S Unit := step fun s => W.putCtx c (f (W.ctx c s)) s
def modVar (W : World O E S) (v : O) (f : Var O → Var O) : L E S Unit := step fun s => W.putVar v (f (W.var v s)) s
/-- An exception of the outside is taken for the answer x. -/
def calm {α : Type} (x : α) (f : Op E S α) : Op E S α := fun s => match f s with | (.error _, s) => (.ok x, s) | r => r
/-- The context itself -/
theorem getVars_wrong1 : ¬Law { fns with getVars := fun _ c => return c } := fun q => noC (fun y => law.getVars W1 1000 c1 y) (fun y => q.getVars W1 1000 c1 y) (by decide +kernel)
/-- A copy of the mapping -/
theorem getVars_wrong2 : ¬Law { fns with getVars := fun W c => do let v ← getVars_ W c; make fun s => W.H.newTree (W.H.tree v s).1 (W.H.tree v s).2 s } := fun q => noC (fun y => law.getVars W1 1000 c1 y) (fun y => q.getVars W1 1000 c1 y) (by decide +kernel)
/-- The empty hamt for a context that is cleared -/
theorem getVars_wrong3 : ¬Law { fns with getVars := fun W c => withS fun s => return (W.ctx c s).vars.getD W.H.empty } := fun q => noC (fun y => law.getVars W1 1002 c1 y) (fun y => q.getVars W1 1002 c1 y) (by decide +kernel)
/-- The context itself -/
theorem curVars_wrong1 : ¬Law { fns with curVars := fun _ c => return c } := fun q => noC (fun y => law.curVars W1 1000 c1 y) (fun y => q.curVars W1 1000 c1 y) (by decide +kernel)
/-- A copy of the mapping -/
theorem curVars_wrong2 : ¬Law { fns with curVars := fun W c => do let v ← getVars_ W c; make fun s => W.H.newTree (W.H.tree v s).1 (W.H.tree v s).2 s } := fun q => noC (fun y => law.curVars W1 1000 c1 y) (fun y => q.curVars W1 1000 c1 y) (by decide +kernel)
/-- The empty hamt for a context that is cleared -/
theorem curVars_wrong3 : ¬Law { fns with curVars := fun W c => withS fun s => return (W.ctx c s).vars.getD W.H.empty } := fun q => noC (fun y => law.curVars W1 1002 c1 y) (fun y => q.curVars W1 1002 c1 y) (by decide +kernel)
/-- The old mapping is not given back -/
theorem setVars_wrong1 : ¬Law { fns with setVars := fun W c v => modCtx W c fun x => { x with vars := some v } } := fun q => noC (fun y => law.setVars W1 1001 702 c1 y) (fun y => q.setVars W1 1001 702 c1 y) (by decide +kernel)
/-- The old mapping is not exchanged -/
theorem setVars_wrong2 : ¬Law { fns with setVars := fun W c _ => withS fun s => match (W.ctx c s).vars with | some o => step (W.drop o) | none => return () } := fun q => noC (fun y => law.setVars W1 1001 702 c1 y) (fun y => q.setVars W1 1001 702 c1 y) (by decide +kernel)
/-- The previous context is lost -/
theorem setVars_wrong3 : ¬Law { fns with setVars := fun W c v => do setVars_ W c v; modCtx W c fun x => { x with prev := none } } := fun q => noC (fun y => law.setVars W1 1001 702 c1 y) (fun y => q.setVars W1 1001 702 c1 y) (by decide +kernel)
/-- A new object -/
theorem newHamt_wrong1 : ¬Law { fns with newHamt := fun W => make fun s => W.H.newTree emptyNode 0 s } := fun q => noC (fun y => law.newHamt W1 c1 y) (fun y => q.newHamt W1 c1 y) (by decide +kernel)
/-- None -/
theorem newHamt_wrong2 : ¬Law { fns with newHamt := fun W => return W.H.none } := fun q => noC (fun y => law.newHamt W1 c1 y) (fun y => q.newHamt W1 c1 y) (by decide +kernel)
/-- TypeError -/
theorem newHamt_wrong3 : ¬Law { fns with newHamt := fun _ => fail "TypeError" "no hamt" } := fun q => noC (fun y => law.newHamt W1 c1 y) (fun y => q.newHamt W1 c1 y) (by decide +kernel)
/-- It counts as entered -/
theorem new_wrong1 : ¬Law { fns with new := fun W => do let c ← newEmpty_ W; modCtx W c fun x => { x with entered := true }; return c } := fun q => noC (fun y => law.new W1 c1 y) (fun y => q.new W1 c1 y) (by decide +kernel)
/-- The context of the thread is its previous one -/
theorem new_wrong2 : ¬Law { fns with new := fun W => do let c ← newEmpty_ W; step (fun s => W.putCtx c { W.ctx c s with prev := (W.ts s).context } s); return c } := fun q => noC (fun y => law.new W1 c1 y) (fun y => q.new W1 c1 y) (by decide +kernel)
/-- It begins with the values of the current context -/
theorem new_wrong3 : ¬Law { fns with new := fun W => copyCurrent_ W } := fun q => noC (fun y => law.new W1 c1 y) (fun y => q.new W1 c1 y) (by decide +kernel)
/-- It counts as entered -/
theorem newEmpty_wrong1 : ¬Law { fns with newEmpty := fun W => do let c ← newEmpty_ W; modCtx W c fun x => { x with entered := true }; return c } := fun q => noC (fun y => law.newEmpty W1 c1 y) (fun y => q.newEmpty W1 c1 y) (by decide +kernel)
/-- The context of the thread is its previous one -/
theorem newEmpty_wrong2 : ¬Law { fns with newEmpty := fun W => do let c ← newEmpty_ W; step (fun s => W.putCtx c { W.ctx c s with prev := (W.ts s).context } s); return c } := fun q => noC (fun y => law.newEmpty W1 c1 y) (fun y => q.newEmpty W1 c1 y) (by decide +kernel)
/-- It begins with the values of the current context -/
theorem newEmpty_wrong3 : ¬Law { fns with newEmpty := fun W => copyCurrent_ W } := fun q => noC (fun y => law.newEmpty W1 c1 y) (fun y => q.newEmpty W1 c1 y) (by decide +kernel)
/-- The same context -/
theorem copy_wrong1 : ¬Law { fns with copy := fun _ c => return c } := fun q => noC (fun y => law.copy W1 1001 c1 y) (fun y => q.copy W1 1001 c1 y) (by decide +kernel)
/-- The copy is entered as its original -/
theorem copy_wrong2 : ¬Law { fns with copy := fun W c => do tcheck W.isCtx c "an instance of Context was expected"; let r ← copyOf_ W c; step (fun s => W.putCtx r { W.ctx r s with entered := (W.ctx c s).entered } s); return r } := fun q => noC (fun y => law.copy W1 1001 c1 y) (fun y => q.copy W1 1001 c1 y) (by decide +kernel)
/-- The copy has the previous context too -/
theorem copy_wrong3 : ¬Law { fns with copy := fun W c => do tcheck W.isCtx c "an instance of Context was expected"; let r ← copyOf_ W c; step (fun s => W.putCtx r { W.ctx r s with prev := (W.ctx c s).prev } s); return r } := fun q => noC (fun y => law.copy W1 1001 c1 y) (fun y => q.copy W1 1001 c1 y) (by decide +kernel)
/-- An empty context -/
theorem copy_wrong4 : ¬Law { fns with copy := fun W _ => newEmpty_ W } := fun q => noC (fun y => law.copy W1 1001 c1 y) (fun y => q.copy W1 1001 c1 y) (by decide +kernel)
/-- No check of the type -/
theorem copy_wrong5 : ¬Law { fns with copy := fun W c => copyOf_ W c } := fun q => noC (fun y => law.copy W1 1 c1 y) (fun y => q.copy W1 1 c1 y) (by decide +kernel)
/-- The same context -/
theorem ctxCopy_wrong1 : ¬Law { fns with ctxCopy := fun _ c => return c } := fun q => noC (fun y => law.ctxCopy W1 1001 c1 y) (fun y => q.ctxCopy W1 1001 c1 y) (by decide +kernel)
/-- The copy is entered as its original -/
theorem ctxCopy_wrong2 : ¬Law { fns with ctxCopy := fun W c => do let r ← copyOf_ W c; step (fun s => W.putCtx r { W.ctx r s with entered := (W.ctx c s).entered } s); return r } := fun q => noC (fun y => law.ctxCopy W1 1001 c1 y) (fun y => q.ctxCopy W1 1001 c1 y) (by decide +kernel)
/-- The copy has the previous context too -/
theorem ctxCopy_wrong3 : ¬Law { fns with ctxCopy := fun W c => do let r ← copyOf_ W c; step (fun s => W.putCtx r { W.ctx r s with prev := (W.ctx c s).prev } s); return r } := fun q => noC (fun y => law.ctxCopy W1 1001 c1 y) (fun y => q.ctxCopy W1 1001 c1 y) (by decide +kernel)
/-- An empty context -/
theorem ctxCopy_wrong4 : ¬Law { fns with ctxCopy := fun W _ => newEmpty_ W } := fun q => noC (fun y => law.ctxCopy W1 1001 c1 y) (fun y => q.ctxCopy W1 1001 c1 y) (by decide +kernel)
/-- The context itself -/
theorem copyCurrent_wrong1 : ¬Law { fns with copyCurrent := fun W => current_ W } := fun q => noC (fun y => law.copyCurrent W1 c1 y) (fun y => q.copyCurrent W1 c1 y) (by decide +kernel)
/-- An empty one -/
theorem copyCurrent_wrong2 : ¬Law { fns with copyCurrent := fun W => newEmpty_ W } := fun q => noC (fun y => law.copyCurrent W1 c1 y) (fun y => q.copyCurrent W1 c1 y) (by decide +kernel)
/-- The previous context is copied -/
theorem copyCurrent_wrong3 : ¬Law { fns with copyCurrent := fun W => withS fun s => copyOf_ W (((W.ts s).context.bind fun c => (W.ctx c s).prev).getD W.H.none) } := fun q => noC (fun y => law.copyCurrent W1 c1 y) (fun y => q.copyCurrent W1 c1 y) (by decide +kernel)
/-- Without a context no context is made for the thread -/
theorem copyCurrent_wrong4 : ¬Law { fns with copyCurrent := fun W => withS fun s => match (W.ts s).context with | some c => copyOf_ W c | none => newEmpty_ W } := fun q => noC (fun y => law.copyCurrent W1 c2 y) (fun y => q.copyCurrent W1 c2 y) (by decide +kernel)
/-- The switches are not counted -/
theorem switched_wrong1 : ¬Law { fns with switched := fun W => withS fun s => notify_ W 1 (W.ts s).context } := fun q => noC (fun y => law.switched W1 c1 y) (fun y => q.switched W1 c1 y) (by decide +kernel)
/-- The watchers get None -/
theorem switched_wrong2 : ¬Law { fns with switched := fun W => do step (fun s => W.putTs { W.ts s with ver := ((W.ts s).ver + 1) % 2 ^ 64 } s); notify_ W 1 none } := fun q => noC (fun y => law.switched W1 c1 y) (fun y => q.switched W1 c1 y) (by decide +kernel)
/-- The watchers are not told -/
theorem switched_wrong3 : ¬Law { fns with switched := fun W => step fun s => W.putTs { W.ts s with ver := ((W.ts s).ver + 1) % 2 ^ 64 } s } := fun q => noC (fun y => law.switched W1 c1 y) (fun y => q.switched W1 c1 y) (by decide +kernel)
/-- Another event -/
theorem switched_wrong4 : ¬Law { fns with switched := fun W => do step (fun s => W.putTs { W.ts s with ver := ((W.ts s).ver + 1) % 2 ^ 64 } s); withS fun s => notify_ W 2 (W.ts s).context } := fun q => noC (fun y => law.switched W1 c1 y) (fun y => q.switched W1 c1 y) (by decide +kernel)
/-- A context that is entered already is taken -/
theorem enterTs_wrong1 : ¬Law { fns with enterTs := fun W c => do modCtx W c (fun x => { x with entered := false }); enter_ W c } := fun q => noC (fun y => law.enterTs W1 1004 c1 y) (fun y => q.enterTs W1 1004 c1 y) (by decide +kernel)
/-- The previous context is not kept -/
theorem enterTs_wrong2 : ¬Law { fns with enterTs := fun W c => enter_ { W with putCtx := fun o x => W.putCtx o { x with prev := none } } c } := fun q => noC (fun y => law.enterTs W1 1000 c1 y) (fun y => q.enterTs W1 1000 c1 y) (by decide +kernel)
/-- Nothing is told and counted -/
theorem enterTs_wrong3 : ¬Law { fns with enterTs := fun W c => do tcheck W.isCtx c "an instance of Context was expected"; step fun s => W.putTs { W.ts s with context := some c } (W.putCtx c { W.ctx c s with entered := true, prev := (W.ts s).context } s) } := fun q => noC (fun y => law.enterTs W1 1000 c1 y) (fun y => q.enterTs W1 1000 c1 y) (by decide +kernel)
/-- No check of the type -/
theorem enterTs_wrong4 : ¬Law { fns with enterTs := fun W c => enter_ { W with isCtx := fun _ _ => true } c } := fun q => noC (fun y => law.enterTs W1 1 c1 y) (fun y => q.enterTs W1 1 c1 y) (by decide +kernel)
/-- A context that is entered already is taken -/
theorem enter_wrong1 : ¬Law { fns with enter := fun W c => do modCtx W c (fun x => { x with entered := false }); enter_ W c } := fun q => noC (fun y => law.enter W1 1004 c1 y) (fun y => q.enter W1 1004 c1 y) (by decide +kernel)
/-- The previous context is not kept -/
theorem enter_wrong2 : ¬Law { fns with enter := fun W c => enter_ { W with putCtx := fun o x => W.putCtx o { x with prev := none } } c } := fun q => noC (fun y => law.enter W1 1000 c1 y) (fun y => q.enter W1 1000 c1 y) (by decide +kernel)
/-- Nothing is told and counted -/
theorem enter_wrong3 : ¬Law { fns with enter := fun W c => do tcheck W.isCtx c "an instance of Context was expected"; step fun s => W.putTs { W.ts s with context := some c } (W.putCtx c { W.ctx c s with entered := true, prev := (W.ts s).context } s) } := fun q => noC (fun y => law.enter W1 1000 c1 y) (fun y => q.enter W1 1000 c1 y) (by decide +kernel)
/-- No check of the type -/
theorem enter_wrong4 : ¬Law { fns with enter := fun W c => enter_ { W with isCtx := fun _ _ => true } c } := fun q => noC (fun y => law.enter W1 1 c1 y) (fun y => q.enter W1 1 c1 y) (by decide +kernel)
/-- A context that is not entered is taken -/
theorem exitTs_wrong1 : ¬Law { fns with exitTs := fun W c => do modCtx W c (fun x => { x with entered := true }); exit_ W c } := fun q => noC (fun y => law.exitTs W1 1003 c1 y) (fun y => q.exitTs W1 1003 c1 y) (by decide +kernel)
/-- A context that is not the current one is taken -/
theorem exitTs_wrong2 : ¬Law { fns with exitTs := fun W c => do step (fun s => W.putTs { W.ts s with context := some c } s); exit_ W c } := fun q => noC (fun y => law.exitTs W1 1004 c1 y) (fun y => q.exitTs W1 1004 c1 y) (by decide +kernel)
/-- The context stays entered -/
theorem exitTs_wrong3 : ¬Law { fns with exitTs := fun W c => exit_ { W with putCtx := fun o x => W.putCtx o { x with entered := true } } c } := fun q => noC (fun y => law.exitTs W1 1001 c1 y) (fun y => q.exitTs W1 1001 c1 y) (by decide +kernel)
/-- The thread has no context behind it -/
theorem exitTs_wrong4 : ¬Law { fns with exitTs := fun W c => do modCtx W c (fun x => { x with prev := none }); exit_ W c } := fun q => noC (fun y => law.exitTs W1 1001 c1 y) (fun y => q.exitTs W1 1001 c1 y) (by decide +kernel)
/-- A context that is not entered is taken -/
theorem exit_wrong1 : ¬Law { fns with exit := fun W c => do modCtx W c (fun x => { x with entered := true }); exit_ W c } := fun q => noC (fun y => law.exit W1 1003 c1 y) (fun y => q.exit W1 1003 c1 y) (by decide +kernel)
/-- A context that is not the current one is taken -/
theorem exit_wrong2 : ¬Law { fns with exit := fun W c => do step (fun s => W.putTs { W.ts s with context := some c } s); exit_ W c } := fun q => noC (fun y => law.exit W1 1004 c1 y) (fun y => q.exit W1 1004 c1 y) (by decide +kernel)
/-- The context stays entered -/
theorem exit_wrong3 : ¬Law { fns with exit := fun W c => exit_ { W with putCtx := fun o x => W.putCtx o { x with entered := true } } c } := fun q => noC (fun y => law.exit W1 1001 c1 y) (fun y => q.exit W1 1001 c1 y) (by decide +kernel)
/-- The thread has no context behind it -/
theorem exit_wrong4 : ¬Law { fns with exit := fun W c => do modCtx W c (fun x => { x with prev := none }); exit_ W c } := fun q => noC (fun y => law.exit W1 1001 c1 y) (fun y => q.exit W1 1001 c1 y) (by decide +kernel)
/-- The default is dropped -/
theorem varNew_wrong1 : ¬Law { fns with varNew := fun W n _ => varNew_ W n none } := fun q => noC (fun y => law.varNew W1 [120] (some 7) c1 y) (fun y => q.varNew W1 [120] (some 7) c1 y) (by decide +kernel)
/-- The exception of the name is dropped -/
theorem varNew_wrong2 : ¬Law { fns with varNew := fun W n d => varNew_ { W with fromUtf8 := fun b => calm W.H.none (W.fromUtf8 b) } n d } := fun q => noC (fun y => law.varNew W1 [] (some 7) c1 y) (fun y => q.varNew W1 [] (some 7) c1 y) (by decide +kernel)
/-- None is the default without one -/
theorem varNew_wrong3 : ¬Law { fns with varNew := fun W n d => varNew_ W n (some (d.getD W.H.none)) } := fun q => noC (fun y => law.varNew W1 [120] none c1 y) (fun y => q.varNew W1 [120] none c1 y) (by decide +kernel)
/-- The default of the variable comes first -/
theorem varGet_wrong1 : ¬Law { fns with varGet := fun W v d => withS fun s => varGet_ W v (match (W.var v s).dflt with | some x => some x | none => d) } := fun q => noC (fun y => law.varGet W1 4 (some 50) c1 y) (fun y => q.varGet W1 4 (some 50) c1 y) (by decide +kernel)
/-- The number of switches is not looked at -/
theorem varGet_wrong2 : ¬Law { fns with varGet := fun W v d => do step (fun s => W.putVar v { W.var v s with tsver := (W.ts s).ver } s); varGet_ W v d } := fun q => noC (fun y => law.varGet W1 3 none c1 y) (fun y => q.varGet W1 3 none c1 y) (by decide +kernel)
/-- The thread is not looked at -/
theorem varGet_wrong3 : ¬Law { fns with varGet := fun W v d => do step (fun s => W.putVar v { W.var v s with tsid := (W.ts s).id } s); varGet_ W v d } := fun q => noC (fun y => law.varGet W1 4 (some 50) c1 y) (fun y => q.varGet W1 4 (some 50) c1 y) (by decide +kernel)
/-- The value does not go into the cache -/
theorem varGet_wrong4 : ¬Law { fns with varGet := fun W v d => varGet_ { W with putVar := fun _ _ s => s } v d } := fun q => noC (fun y => law.varGet W1 1 none c1 y) (fun y => q.varGet W1 1 none c1 y) (by decide +kernel)
/-- The default goes into the cache -/
theorem varGet_wrong5 : ¬Law { fns with varGet := fun W v d => do let r ← varGet_ W v d; step (fun s => W.putVar v { W.var v s with cached := r, tsid := (W.ts s).id, tsver := (W.ts s).ver } s); return r } := fun q => noC (fun y => law.varGet W1 4 (some 50) c1 y) (fun y => q.varGet W1 4 (some 50) c1 y) (by decide +kernel)
/-- No check of the type -/
theorem varGet_wrong6 : ¬Law { fns with varGet := fun W v d => varGet_ { W with isVar := fun _ _ => true } v d } := fun q => noC (fun y => law.varGet W1 1000 none c1 y) (fun y => q.varGet W1 1000 none c1 y) (by decide +kernel)
/-- The token has no old value -/
theorem varSet_wrong1 : ¬Law { fns with varSet := fun W v x => varSet_ { W with newTok := fun t => W.newTok { t with old := none } } v x } := fun q => noC (fun y => law.varSet W1 1 60 c1 y) (fun y => q.varSet W1 1 60 c1 y) (by decide +kernel)
/-- The cache is not written -/
theorem varSet_wrong2 : ¬Law { fns with varSet := fun W v x => do let t ← varSet_ W v x; modVar W v (fun y => { y with cached := none }); return t } := fun q => noC (fun y => law.varSet W1 1 60 c1 y) (fun y => q.varSet W1 1 60 c1 y) (by decide +kernel)
/-- The old value is the answer -/
theorem varSet_wrong3 : ¬Law { fns with varSet := fun W v x => do let t ← varSet_ W v x; withS fun s => return (W.tok t s).old.getD W.missing } := fun q => noC (fun y => law.varSet W1 1 60 c1 y) (fun y => q.varSet W1 1 60 c1 y) (by decide +kernel)
/-- The token is of the context before -/
theorem varSet_wrong4 : ¬Law { fns with varSet := fun W v x => do let t ← varSet_ W v x; step (fun s => W.putTok t { W.tok t s with ctx := ((W.ts s).context.bind fun c => (W.ctx c s).prev).getD W.H.none } s); return t } := fun q => noC (fun y => law.varSet W1 1 60 c1 y) (fun y => q.varSet W1 1 60 c1 y) (by decide +kernel)
/-- The token has no old value -/
theorem pySet_wrong1 : ¬Law { fns with pySet := fun W v x => varSet_ { W with newTok := fun t => W.newTok { t with old := none } } v x } := fun q => noC (fun y => law.pySet W1 1 60 c1 y) (fun y => q.pySet W1 1 60 c1 y) (by decide +kernel)
/-- The cache is not written -/
theorem pySet_wrong2 : ¬Law { fns with pySet := fun W v x => do let t ← varSet_ W v x; modVar W v (fun y => { y with cached := none }); return t } := fun q => noC (fun y => law.pySet W1 1 60 c1 y) (fun y => q.pySet W1 1 60 c1 y) (by decide +kernel)
/-- The old value is the answer -/
theorem pySet_wrong3 : ¬Law { fns with pySet := fun W v x => do let t ← varSet_ W v x; withS fun s => return (W.tok t s).old.getD W.missing } := fun q => noC (fun y => law.pySet W1 1 60 c1 y) (fun y => q.pySet W1 1 60 c1 y) (by decide +kernel)
/-- The token is of the context before -/
theorem pySet_wrong4 : ¬Law { fns with pySet := fun W v x => do let t ← varSet_ W v x; step (fun s => W.putTok t { W.tok t s with ctx := ((W.ts s).context.bind fun c => (W.ctx c s).prev).getD W.H.none } s); return t } := fun q => noC (fun y => law.pySet W1 1 60 c1 y) (fun y => q.pySet W1 1 60 c1 y) (by decide +kernel)
/-- A used token is taken -/
theorem varReset_wrong1 : ¬Law { fns with varReset := fun W v t => do step (fun s => W.putTok t { W.tok t s with used := false } s); varReset_ W v t } := fun q => noC (fun y => law.varReset W1 1 1201 c1 y) (fun y => q.varReset W1 1 1201 c1 y) (by decide +kernel)
/-- The token can be used again -/
theorem varReset_wrong2 : ¬Law { fns with varReset := fun W v t => do varReset_ W v t; step fun s => W.putTok t { W.tok t s with used := false } s } := fun q => noC (fun y => law.varReset W1 1 1200 c1 y) (fun y => q.varReset W1 1 1200 c1 y) (by decide +kernel)
/-- The variable of the token is not compared -/
theorem varReset_wrong3 : ¬Law { fns with varReset := fun W v t => withS fun s => varReset_ W (if W.isVar v s = true then (W.tok t s).var else v) t } := fun q => noC (fun y => law.varReset W1 1 1202 c1 y) (fun y => q.varReset W1 1 1202 c1 y) (by decide +kernel)
/-- The context of the token is not compared -/
theorem varReset_wrong4 : ¬Law { fns with varReset := fun W v t => do step (fun s => W.putTok t { W.tok t s with ctx := (W.ts s).context.getD W.H.none } s); varReset_ W v t } := fun q => noC (fun y => law.varReset W1 1 1203 c1 y) (fun y => q.varReset W1 1 1203 c1 y) (by decide +kernel)
/-- The value is not taken away -/
theorem varReset_wrong5 : ¬Law { fns with varReset := fun W v t => varReset_ { W with tok := fun t s => { W.tok t s with old := some ((W.tok t s).old.getD W.missing) } } v t } := fun q => noC (fun y => law.varReset W1 1 1204 c1 y) (fun y => q.varReset W1 1 1204 c1 y) (by decide +kernel)
/-- It counts as entered -/
theorem alloc_wrong1 : ¬Law { fns with alloc := fun W => make (W.newCtx ⟨none, none, true⟩) } := fun q => noC (fun y => law.alloc W1 c1 y) (fun y => q.alloc W1 c1 y) (by decide +kernel)
/-- It has the empty mapping -/
theorem alloc_wrong2 : ¬Law { fns with alloc := fun W => make (W.newCtx ⟨some W.H.empty, none, false⟩) } := fun q => noC (fun y => law.alloc W1 c1 y) (fun y => q.alloc W1 c1 y) (by decide +kernel)
/-- It has a previous context -/
theorem alloc_wrong3 : ¬Law { fns with alloc := fun W => withS fun s => make (W.newCtx ⟨none, (W.ts s).context, false⟩) } := fun q => noC (fun y => law.alloc W1 c1 y) (fun y => q.alloc W1 c1 y) (by decide +kernel)
/-- The mapping is left out -/
theorem newFromVars_wrong1 : ¬Law { fns with newFromVars := fun W _ => newEmpty_ W } := fun q => noC (fun y => law.newFromVars W1 701 c1 y) (fun y => q.newFromVars W1 701 c1 y) (by decide +kernel)
/-- A copy of the mapping -/
theorem newFromVars_wrong2 : ¬Law { fns with newFromVars := fun W v => do let m ← make (fun s => W.H.newTree (W.H.tree v s).1 (W.H.tree v s).2 s); newFromVars_ W m } := fun q => noC (fun y => law.newFromVars W1 701 c1 y) (fun y => q.newFromVars W1 701 c1 y) (by decide +kernel)
/-- It counts as entered -/
theorem newFromVars_wrong3 : ¬Law { fns with newFromVars := fun W v => do let c ← newFromVars_ W v; modCtx W c fun x => { x with entered := true }; return c } := fun q => noC (fun y => law.newFromVars W1 701 c1 y) (fun y => q.newFromVars W1 701 c1 y) (by decide +kernel)
/-- The new context is not kept -/
theorem current_wrong1 : ¬Law { fns with current := fun W => withS fun s => match (W.ts s).context with | some c => return c | none => newEmpty_ W } := fun q => noC (fun y => law.current W1 c2 y) (fun y => q.current W1 c2 y) (by decide +kernel)
/-- None without a context -/
theorem current_wrong2 : ¬Law { fns with current := fun W => withS fun s => return (W.ts s).context.getD W.H.none } := fun q => noC (fun y => law.current W1 c2 y) (fun y => q.current W1 c2 y) (by decide +kernel)
/-- A copy -/
theorem current_wrong3 : ¬Law { fns with current := fun W => copyCurrent_ W } := fun q => noC (fun y => law.current W1 c1 y) (fun y => q.current W1 c1 y) (by decide +kernel)
/-- Each key is taken -/
theorem checkKey_wrong1 : ¬Law { fns with checkKey := fun _ _ => return () } := fun q => noC (fun y => law.checkKey W1 1000 c1 y) (fun y => q.checkKey W1 1000 c1 y) (by decide +kernel)
/-- KeyError -/
theorem checkKey_wrong2 : ¬Law { fns with checkKey := fun W k => withS fun s => if W.isVar k s = true then return () else do let r ← op (W.repr k); fail "KeyError" s!"a ContextVar key was expected, got {r}" } := fun q => noC (fun y => law.checkKey W1 1000 c1 y) (fun y => q.checkKey W1 1000 c1 y) (by decide +kernel)
/-- An exception of repr() is dropped -/
theorem checkKey_wrong3 : ¬Law { fns with checkKey := fun W k => checkKey_ { W with repr := fun o => calm "?" (W.repr o) } k } := fun q => noC (fun y => law.checkKey W1 99 c1 y) (fun y => q.checkKey W1 99 c1 y) (by decide +kernel)
/-- Arguments are not looked at -/
theorem ctxNew_wrong1 : ¬Law { fns with ctxNew := fun W _ k => ctxNew_ W [] k } := fun q => noC (fun y => law.ctxNew W1 [7] [] c1 y) (fun y => q.ctxNew W1 [7] [] c1 y) (by decide +kernel)
/-- Keywords are not looked at -/
theorem ctxNew_wrong2 : ¬Law { fns with ctxNew := fun W a _ => ctxNew_ W a [] } := fun q => noC (fun y => law.ctxNew W1 [] [("a", 7)] c1 y) (fun y => q.ctxNew W1 [] [("a", 7)] c1 y) (by decide +kernel)
/-- It begins with the values of the current context -/
theorem ctxNew_wrong3 : ¬Law { fns with ctxNew := fun W a k => if a.length ≠ 0 ∨ k.length ≠ 0 then ctxNew_ W a k else copyCurrent_ W } := fun q => noC (fun y => law.ctxNew W1 [] [] c1 y) (fun y => q.ctxNew W1 [] [] c1 y) (by decide +kernel)
/-- The mapping goes first -/
theorem ctxClear_wrong1 : ¬Law { fns with ctxClear := fun W c => do withS (fun s => do let v := (W.ctx c s).vars; modCtx W c (fun x => { x with vars := none }); match v with | some p => step (W.drop p) | none => return ()); ctxClear_ W c } := fun q => noC (fun y => law.ctxClear W1 1001 c1 y) (fun y => q.ctxClear W1 1001 c1 y) (by decide +kernel)
/-- The previous context is not given back -/
theorem ctxClear_wrong2 : ¬Law { fns with ctxClear := fun W c => do modCtx W c (fun x => { x with prev := none }); ctxClear_ W c } := fun q => noC (fun y => law.ctxClear W1 1001 c1 y) (fun y => q.ctxClear W1 1001 c1 y) (by decide +kernel)
/-- The mapping stays -/
theorem ctxClear_wrong3 : ¬Law { fns with ctxClear := fun W c => do modCtx W c (fun x => { x with prev := none }) } := fun q => noC (fun y => law.ctxClear W1 1001 c1 y) (fun y => q.ctxClear W1 1001 c1 y) (by decide +kernel)
/-- The weak references are not told -/
theorem ctxDealloc_wrong1 : ¬Law { fns with ctxDealloc := fun W c => do ctxClear_ W c; step (W.H.free c) } := fun q => noC (fun y => law.ctxDealloc W1 1000 c1 y) (fun y => q.ctxDealloc W1 1000 c1 y) (by decide +kernel)
/-- The memory is freed first -/
theorem ctxDealloc_wrong2 : ¬Law { fns with ctxDealloc := fun W c => do withS (fun s => if W.H.weak c s = true then step (W.H.clearWeak c) else return ()); step (W.H.free c); ctxClear_ W c } := fun q => noC (fun y => law.ctxDealloc W1 1000 c1 y) (fun y => q.ctxDealloc W1 1000 c1 y) (by decide +kernel)
/-- The fields are not cleared -/
theorem ctxDealloc_wrong3 : ¬Law { fns with ctxDealloc := fun W c => do withS (fun s => if W.H.weak c s = true then step (W.H.clearWeak c) else return ()); step (W.H.free c) } := fun q => noC (fun y => law.ctxDealloc W1 1000 c1 y) (fun y => q.ctxDealloc W1 1000 c1 y) (by decide +kernel)
/-- An iterator of the items -/
theorem ctxIter_wrong1 : ¬Law { fns with ctxIter := fun W c => ctxIter_ W .items c } := fun q => noC (fun y => law.ctxIter W1 1001 c1 y) (fun y => q.ctxIter W1 1001 c1 y) (by decide +kernel)
/-- An iterator of the values -/
theorem ctxIter_wrong2 : ¬Law { fns with ctxIter := fun W c => ctxIter_ W .values c } := fun q => noC (fun y => law.ctxIter W1 1001 c1 y) (fun y => q.ctxIter W1 1001 c1 y) (by decide +kernel)
/-- The values of the current context -/
theorem ctxIter_wrong3 : ¬Law { fns with ctxIter := fun W _ => do let c ← current_ W; ctxIter_ W .keys c } := fun q => noC (fun y => law.ctxIter W1 1000 c1 y) (fun y => q.ctxIter W1 1000 c1 y) (by decide +kernel)
/-- An iterator of the keys -/
theorem ctxItems_wrong1 : ¬Law { fns with ctxItems := fun W c => ctxIter_ W .keys c } := fun q => noC (fun y => law.ctxItems W1 1001 c1 y) (fun y => q.ctxItems W1 1001 c1 y) (by decide +kernel)
/-- An iterator of the values -/
theorem ctxItems_wrong2 : ¬Law { fns with ctxItems := fun W c => ctxIter_ W .values c } := fun q => noC (fun y => law.ctxItems W1 1001 c1 y) (fun y => q.ctxItems W1 1001 c1 y) (by decide +kernel)
/-- The values of the current context -/
theorem ctxItems_wrong3 : ¬Law { fns with ctxItems := fun W _ => do let c ← current_ W; ctxIter_ W .items c } := fun q => noC (fun y => law.ctxItems W1 1000 c1 y) (fun y => q.ctxItems W1 1000 c1 y) (by decide +kernel)
/-- An iterator of the items -/
theorem ctxKeys_wrong1 : ¬Law { fns with ctxKeys := fun W c => ctxIter_ W .items c } := fun q => noC (fun y => law.ctxKeys W1 1001 c1 y) (fun y => q.ctxKeys W1 1001 c1 y) (by decide +kernel)
/-- An iterator of the values -/
theorem ctxKeys_wrong2 : ¬Law { fns with ctxKeys := fun W c => ctxIter_ W .values c } := fun q => noC (fun y => law.ctxKeys W1 1001 c1 y) (fun y => q.ctxKeys W1 1001 c1 y) (by decide +kernel)
/-- The values of the current context -/
theorem ctxKeys_wrong3 : ¬Law { fns with ctxKeys := fun W _ => do let c ← current_ W; ctxIter_ W .keys c } := fun q => noC (fun y => law.ctxKeys W1 1000 c1 y) (fun y => q.ctxKeys W1 1000 c1 y) (by decide +kernel)
/-- An iterator of the items -/
theorem ctxValues_wrong1 : ¬Law { fns with ctxValues := fun W c => ctxIter_ W .items c } := fun q => noC (fun y => law.ctxValues W1 1001 c1 y) (fun y => q.ctxValues W1 1001 c1 y) (by decide +kernel)
/-- An iterator of the keys -/
theorem ctxValues_wrong2 : ¬Law { fns with ctxValues := fun W c => ctxIter_ W .keys c } := fun q => noC (fun y => law.ctxValues W1 1001 c1 y) (fun y => q.ctxValues W1 1001 c1 y) (by decide +kernel)
/-- The values of the current context -/
theorem ctxValues_wrong3 : ¬Law { fns with ctxValues := fun W _ => do let c ← current_ W; ctxIter_ W .values c } := fun q => noC (fun y => law.ctxValues W1 1000 c1 y) (fun y => q.ctxValues W1 1000 c1 y) (by decide +kernel)
/-- Only identity -/
theorem ctxCompare_wrong1 : ¬Law { fns with ctxCompare := fun W a b c => withS fun s => if W.isCtx b s = true ∧ (c = .eq ∨ c = .ne) then return W.H.ofBool (decide (a = b) != decide (c = .ne)) else return W.H.notImpl } := fun q => noC (fun y => law.ctxCompare W1 1000 1003 .eq c1 y) (fun y => q.ctxCompare W1 1000 1003 .eq c1 y) (by decide +kernel)
/-- The answer of == for != -/
theorem ctxCompare_wrong2 : ¬Law { fns with ctxCompare := fun W a b c => ctxCompare_ W a b (if c = .ne then .eq else c) } := fun q => noC (fun y => law.ctxCompare W1 1000 1003 .ne c1 y) (fun y => q.ctxCompare W1 1000 1003 .ne c1 y) (by decide +kernel)
/-- False for another object -/
theorem ctxCompare_wrong3 : ¬Law { fns with ctxCompare := fun W a b c => do let r ← ctxCompare_ W a b c; return if r = W.H.notImpl then W.H.ofBool false else r } := fun q => noC (fun y => law.ctxCompare W1 1000 7 .eq c1 y) (fun y => q.ctxCompare W1 1000 7 .eq c1 y) (by decide +kernel)
/-- <= is there -/
theorem ctxCompare_wrong4 : ¬Law { fns with ctxCompare := fun W a b c => ctxCompare_ W a b (if c = .le then .eq else c) } := fun q => noC (fun y => law.ctxCompare W1 1000 1003 .le c1 y) (fun y => q.ctxCompare W1 1000 1003 .le c1 y) (by decide +kernel)
/-- One more -/
theorem ctxLen_wrong1 : ¬Law { fns with ctxLen := fun W c => do let n ← ctxLen_ W c; return n + 1 } := fun q => noC (fun y => law.ctxLen W1 1000 c1 y) (fun y => q.ctxLen W1 1000 c1 y) (by decide +kernel)
/-- Zero -/
theorem ctxLen_wrong2 : ¬Law { fns with ctxLen := fun _ _ => return 0 } := fun q => noC (fun y => law.ctxLen W1 1000 c1 y) (fun y => q.ctxLen W1 1000 c1 y) (by decide +kernel)
/-- The length of the current context -/
theorem ctxLen_wrong3 : ¬Law { fns with ctxLen := fun W _ => do let c ← current_ W; ctxLen_ W c } := fun q => noC (fun y => law.ctxLen W1 1004 c1 y) (fun y => q.ctxLen W1 1004 c1 y) (by decide +kernel)
/-- The default of the variable -/
theorem ctxItem_wrong1 : ¬Law { fns with ctxItem := fun W c k => do let r ← ctxGet_ W c [k]; withS fun s => return if r = W.H.none then (W.var k s).dflt.getD r else r } := fun q => noC (fun y => law.ctxItem W1 1000 4 c1 y) (fun y => q.ctxItem W1 1000 4 c1 y) (by decide +kernel)
/-- LookupError -/
theorem ctxItem_wrong2 : ¬Law { fns with ctxItem := fun W c k => ctxItem_ { W with H := { W.H with setObject := fun _ => W.H.setObject "LookupError" } } c k } := fun q => noC (fun y => law.ctxItem W1 1000 4 c1 y) (fun y => q.ctxItem W1 1000 4 c1 y) (by decide +kernel)
/-- None -/
theorem ctxItem_wrong3 : ¬Law { fns with ctxItem := fun W c k => ctxGet_ W c [k] } := fun q => noC (fun y => law.ctxItem W1 1000 4 c1 y) (fun y => q.ctxItem W1 1000 4 c1 y) (by decide +kernel)
/-- The key is not checked -/
theorem ctxItem_wrong4 : ¬Law { fns with ctxItem := fun W c k => ctxItem_ { W with isVar := fun _ _ => true } c k } := fun q => noC (fun y => law.ctxItem W1 1000 1000 c1 y) (fun y => q.ctxItem W1 1000 1000 c1 y) (by decide +kernel)
/-- True for a variable with a default -/
theorem ctxHas_wrong1 : ¬Law { fns with ctxHas := fun W c k => do let r ← ctxHas_ W c k; withS fun s => return r || (W.var k s).dflt.isSome } := fun q => noC (fun y => law.ctxHas W1 1000 4 c1 y) (fun y => q.ctxHas W1 1000 4 c1 y) (by decide +kernel)
/-- The opposite -/
theorem ctxHas_wrong2 : ¬Law { fns with ctxHas := fun W c k => do let r ← ctxHas_ W c k; return !r } := fun q => noC (fun y => law.ctxHas W1 1000 4 c1 y) (fun y => q.ctxHas W1 1000 4 c1 y) (by decide +kernel)
/-- False for another key -/
theorem ctxHas_wrong3 : ¬Law { fns with ctxHas := fun W c k => withS fun s => if W.isVar k s = true then ctxHas_ W c k else return false } := fun q => noC (fun y => law.ctxHas W1 1000 1000 c1 y) (fun y => q.ctxHas W1 1000 1000 c1 y) (by decide +kernel)
/-- KeyError without a default -/
theorem ctxGet_wrong1 : ¬Law { fns with ctxGet := fun W c a => match a with | [k] => ctxItem_ W c k | a => ctxGet_ W c a } := fun q => noC (fun y => law.ctxGet W1 1000 [4] c1 y) (fun y => q.ctxGet W1 1000 [4] c1 y) (by decide +kernel)
/-- The default is dropped -/
theorem ctxGet_wrong2 : ¬Law { fns with ctxGet := fun W c a => ctxGet_ W c (if a.length = 2 then a.take 1 else a) } := fun q => noC (fun y => law.ctxGet W1 1000 [4, 7] c1 y) (fun y => q.ctxGet W1 1000 [4, 7] c1 y) (by decide +kernel)
/-- The default of the variable -/
theorem ctxGet_wrong3 : ¬Law { fns with ctxGet := fun W c a => do let r ← ctxGet_ W c a; withS fun s => return if r = W.H.none then ((a.head?.bind fun k => (W.var k s).dflt).getD r) else r } := fun q => noC (fun y => law.ctxGet W1 1000 [4] c1 y) (fun y => q.ctxGet W1 1000 [4] c1 y) (by decide +kernel)
/-- More arguments are taken -/
theorem ctxGet_wrong4 : ¬Law { fns with ctxGet := fun W c a => ctxGet_ W c (a.take 2) } := fun q => noC (fun y => law.ctxGet W1 1000 [4, 7, 8] c1 y) (fun y => q.ctxGet W1 1000 [4, 7, 8] c1 y) (by decide +kernel)
/-- The context is not left after an exception -/
theorem run_wrong1 : ¬Law { fns with run := fun W c a k => match a with | [] => run_ W c a k | f :: r => do enter_ W c; let x ← op (W.call f r k); exit_ W c; return x } := fun q => noC (fun y => law.run W1 1000 [3101] [] c1 y) (fun y => q.run W1 1000 [3101] [] c1 y) (by decide +kernel)
/-- The arguments are dropped -/
theorem run_wrong2 : ¬Law { fns with run := fun W c a k => run_ W c (a.take 1) k } := fun q => noC (fun y => law.run W1 1000 [3100, 5] [("k", 6)] c1 y) (fun y => q.run W1 1000 [3100, 5] [("k", 6)] c1 y) (by decide +kernel)
/-- The keywords are dropped -/
theorem run_wrong3 : ¬Law { fns with run := fun W c a _ => run_ W c a [] } := fun q => noC (fun y => law.run W1 1000 [3100, 5] [("k", 6)] c1 y) (fun y => q.run W1 1000 [3100, 5] [("k", 6)] c1 y) (by decide +kernel)
/-- The answer is None -/
theorem run_wrong4 : ¬Law { fns with run := fun W c a k => do let _ ← run_ W c a k; return W.H.none } := fun q => noC (fun y => law.run W1 1000 [3100, 5] [("k", 6)] c1 y) (fun y => q.run W1 1000 [3100, 5] [("k", 6)] c1 y) (by decide +kernel)
/-- The context is not entered -/
theorem run_wrong5 : ¬Law { fns with run := fun W c a k => match a with | [] => run_ W c a k | f :: r => op (W.call f r k) } := fun q => noC (fun y => law.run W1 1000 [3100, 5] [("k", 6)] c1 y) (fun y => q.run W1 1000 [3100, 5] [("k", 6)] c1 y) (by decide +kernel)
/-- The cache is not written -/
theorem setVar_wrong1 : ¬Law { fns with setVar := fun W v x => do setVar_ W v x; modVar W v fun y => { y with cached := none } } := fun q => noC (fun y => law.setVar W1 1 60 c1 y) (fun y => q.setVar W1 1 60 c1 y) (by decide +kernel)
/-- Only the cache is written -/
theorem setVar_wrong2 : ¬Law { fns with setVar := fun W v x => step fun s => W.putVar v { W.var v s with cached := some x, tsid := (W.ts s).id, tsver := (W.ts s).ver } s } := fun q => noC (fun y => law.setVar W1 1 60 c1 y) (fun y => q.setVar W1 1 60 c1 y) (by decide +kernel)
/-- The default is changed too -/
theorem setVar_wrong3 : ¬Law { fns with setVar := fun W v x => do setVar_ W v x; modVar W v fun y => { y with dflt := some x } } := fun q => noC (fun y => law.setVar W1 1 60 c1 y) (fun y => q.setVar W1 1 60 c1 y) (by decide +kernel)
/-- The cache stays -/
theorem delVar_wrong1 : ¬Law { fns with delVar := fun W v => withS fun s => do let y := (W.var v s).cached; delVar_ W v; modVar W v fun z => { z with cached := y } } := fun q => noC (fun y => law.delVar W1 2 c1 y) (fun y => q.delVar W1 2 c1 y) (by decide +kernel)
/-- KeyError -/
theorem delVar_wrong2 : ¬Law { fns with delVar := fun W v => delVar_ { W with H := { W.H with setObject := fun _ => W.H.setObject "KeyError" } } v } := fun q => noC (fun y => law.delVar W1 3 c1 y) (fun y => q.delVar W1 3 c1 y) (by decide +kernel)
/-- Nothing for a variable without a value -/
theorem delVar_wrong3 : ¬Law { fns with delVar := fun W v => withS fun s => if ((W.ts s).context.bind fun c => (W.ctx c s).vars).isSome then (do match ← find_ W.H (((W.ts s).context.bind fun c => (W.ctx c s).vars).getD W.H.empty) v with | none => return () | some _ => delVar_ W v) else delVar_ W v } := fun q => noC (fun y => law.delVar W1 3 c1 y) (fun y => q.delVar W1 3 c1 y) (by decide +kernel)
/-- -1 stays -/
theorem varHash_wrong1 : ¬Law { fns with varHash := fun W a n => do let h ← op (W.H.hash n); return (BitVec.ofInt 64 (W.hashPtr a) ^^^ BitVec.ofInt 64 h).toInt } := fun q => noC (fun y => law.varHash W1 60 801 c1 y) (fun y => q.varHash W1 60 801 c1 y) (by decide +kernel)
/-- Only the name -/
theorem varHash_wrong2 : ¬Law { fns with varHash := fun W _ n => op (W.H.hash n) } := fun q => noC (fun y => law.varHash W1 60 801 c1 y) (fun y => q.varHash W1 60 801 c1 y) (by decide +kernel)
/-- Only the address -/
theorem varHash_wrong3 : ¬Law { fns with varHash := fun W a _ => return W.hashPtr a } := fun q => noC (fun y => law.varHash W1 60 801 c1 y) (fun y => q.varHash W1 60 801 c1 y) (by decide +kernel)
/-- An exception of the hash is dropped -/
theorem varHash_wrong4 : ¬Law { fns with varHash := fun W a n => varHash_ { W with H := { W.H with hash := fun k => calm 0 (W.H.hash k) } } a n } := fun q => noC (fun y => law.varHash W1 60 99 c1 y) (fun y => q.varHash W1 60 99 c1 y) (by decide +kernel)
/-- No check of the name -/
theorem newVar_wrong1 : ¬Law { fns with newVar := fun W n d => newVar_ { W with isStr := fun _ _ => true } n d } := fun q => noC (fun y => law.newVar W1 7 none c1 y) (fun y => q.newVar W1 7 none c1 y) (by decide +kernel)
/-- The default is dropped -/
theorem newVar_wrong2 : ¬Law { fns with newVar := fun W n _ => newVar_ W n none } := fun q => noC (fun y => law.newVar W1 801 (some 7) c1 y) (fun y => q.newVar W1 801 (some 7) c1 y) (by decide +kernel)
/-- The hash is not made -/
theorem newVar_wrong3 : ¬Law { fns with newVar := fun W n d => newVar_ { W with newVar := fun a x => W.newVar a { x with hash := 0 } } n d } := fun q => noC (fun y => law.newVar W1 801 (some 7) c1 y) (fun y => q.newVar W1 801 (some 7) c1 y) (by decide +kernel)
/-- The default by place -/
theorem varTpNew_wrong1 : ¬Law { fns with varTpNew := fun W a k => match a, k with | [n, d], [] => newVar_ W n (some d) | a, k => varTpNew_ W a k } := fun q => noC (fun y => law.varTpNew W1 [801, 7] [] c1 y) (fun y => q.varTpNew W1 [801, 7] [] c1 y) (by decide +kernel)
/-- An unknown keyword is not looked at -/
theorem varTpNew_wrong2 : ¬Law { fns with varTpNew := fun W a k => varTpNew_ W a (k.filter fun p => p.1 = "default") } := fun q => noC (fun y => law.varTpNew W1 [801] [("x", 7)] c1 y) (fun y => q.varTpNew W1 [801] [("x", 7)] c1 y) (by decide +kernel)
/-- The keyword is dropped -/
theorem varTpNew_wrong3 : ¬Law { fns with varTpNew := fun W a _ => varTpNew_ W a [] } := fun q => noC (fun y => law.varTpNew W1 [801] [("default", 7)] c1 y) (fun y => q.varTpNew W1 [801] [("default", 7)] c1 y) (by decide +kernel)
/-- No name is taken -/
theorem varTpNew_wrong4 : ¬Law { fns with varTpNew := fun W a k => varTpNew_ W (if a.length = 0 then [W.H.none] else a) k } := fun q => noC (fun y => law.varTpNew W1 [] [] c1 y) (fun y => q.varTpNew W1 [] [] c1 y) (by decide +kernel)
/-- The hash of the address -/
theorem varTpHash_wrong1 : ¬Law { fns with varTpHash := fun W v => return W.hashPtr (W.addr v) } := fun q => noC (fun y => law.varTpHash W1 1 c1 y) (fun y => q.varTpHash W1 1 c1 y) (by decide +kernel)
/-- Zero -/
theorem varTpHash_wrong2 : ¬Law { fns with varTpHash := fun _ _ => return 0 } := fun q => noC (fun y => law.varTpHash W1 1 c1 y) (fun y => q.varTpHash W1 1 c1 y) (by decide +kernel)
/-- The hash of the name -/
theorem varTpHash_wrong3 : ¬Law { fns with varTpHash := fun W v => withS fun s => op (W.H.hash (W.var v s).name) } := fun q => noC (fun y => law.varTpHash W1 1 c1 y) (fun y => q.varTpHash W1 1 c1 y) (by decide +kernel)
/-- The default is left out -/
theorem varRepr_wrong1 : ¬Law { fns with varRepr := fun W v => withS fun s => do let n ← op (W.repr (W.var v s).name); return s!"<ContextVar name={n} at {ptrText (W.addr v)}>" } := fun q => noC (fun y => law.varRepr W1 1 c1 y) (fun y => q.varRepr W1 1 c1 y) (by decide +kernel)
/-- The address is left out -/
theorem varRepr_wrong2 : ¬Law { fns with varRepr := fun W v => varRepr_ { W with addr := fun _ => 0 } v } := fun q => noC (fun y => law.varRepr W1 1 c1 y) (fun y => q.varRepr W1 1 c1 y) (by decide +kernel)
/-- An exception of the name is dropped -/
theorem varRepr_wrong3 : ¬Law { fns with varRepr := fun W v => varRepr_ { W with repr := fun o => calm "?" (W.repr o) } v } := fun q => noC (fun y => law.varRepr W1 3 c1 y) (fun y => q.varRepr W1 3 c1 y) (by decide +kernel)
/-- None without a value -/
theorem pyGet_wrong1 : ¬Law { fns with pyGet := fun W v a => do checkArgs "get" a.length 0 1; let r ← varGet_ W v a.head?; return r.getD W.H.none } := fun q => noC (fun y => law.pyGet W1 3 [] c1 y) (fun y => q.pyGet W1 3 [] c1 y) (by decide +kernel)
/-- KeyError -/
theorem pyGet_wrong2 : ¬Law { fns with pyGet := fun W v a => pyGet_ { W with H := { W.H with setObject := fun _ => W.H.setObject "KeyError" } } v a } := fun q => noC (fun y => law.pyGet W1 3 [] c1 y) (fun y => q.pyGet W1 3 [] c1 y) (by decide +kernel)
/-- The argument is dropped -/
theorem pyGet_wrong3 : ¬Law { fns with pyGet := fun W v a => pyGet_ W v (if a.length = 1 then [] else a) } := fun q => noC (fun y => law.pyGet W1 3 [7] c1 y) (fun y => q.pyGet W1 3 [7] c1 y) (by decide +kernel)
/-- More arguments are taken -/
theorem pyGet_wrong4 : ¬Law { fns with pyGet := fun W v a => pyGet_ W v (a.take 1) } := fun q => noC (fun y => law.pyGet W1 3 [7, 8] c1 y) (fun y => q.pyGet W1 3 [7, 8] c1 y) (by decide +kernel)
/-- The token is the answer -/
theorem pyReset_wrong1 : ¬Law { fns with pyReset := fun W v t => do let _ ← pyReset_ W v t; return t } := fun q => noC (fun y => law.pyReset W1 1 1200 c1 y) (fun y => q.pyReset W1 1 1200 c1 y) (by decide +kernel)
/-- Nothing is done -/
theorem pyReset_wrong2 : ¬Law { fns with pyReset := fun W _ _ => return W.H.none } := fun q => noC (fun y => law.pyReset W1 1 1200 c1 y) (fun y => q.pyReset W1 1 1200 c1 y) (by decide +kernel)
/-- The text of the C function for another type -/
theorem pyReset_wrong3 : ¬Law { fns with pyReset := fun W v t => do varReset_ W v t; return W.H.none } := fun q => noC (fun y => law.pyReset W1 1 7 c1 y) (fun y => q.pyReset W1 1 7 c1 y) (by decide +kernel)
/-- TypeError -/
theorem tokNew_wrong1 : ¬Law { fns with tokNew := fun _ _ _ _ => fail "TypeError" "Tokens can only be created by ContextVars" } := fun q => noC (fun y => law.tokNew W1 900 [] [] c1 y) (fun y => q.tokNew W1 900 [] [] c1 y) (by decide +kernel)
/-- A token is made -/
theorem tokNew_wrong2 : ¬Law { fns with tokNew := fun W _ _ _ => make (W.newTok ⟨W.H.none, W.H.none, none, false⟩) } := fun q => noC (fun y => law.tokNew W1 900 [] [] c1 y) (fun y => q.tokNew W1 900 [] [] c1 y) (by decide +kernel)
/-- Token.MISSING -/
theorem tokNew_wrong3 : ¬Law { fns with tokNew := fun W _ _ _ => return W.missing } := fun q => noC (fun y => law.tokNew W1 900 [] [] c1 y) (fun y => q.tokNew W1 900 [] [] c1 y) (by decide +kernel)
/-- That it was used is left out -/
theorem tokRepr_wrong1 : ¬Law { fns with tokRepr := fun W t => tokRepr_ { W with tok := fun t s => { W.tok t s with used := false } } t } := fun q => noC (fun y => law.tokRepr W1 1201 c1 y) (fun y => q.tokRepr W1 1201 c1 y) (by decide +kernel)
/-- The address of the variable -/
theorem tokRepr_wrong2 : ¬Law { fns with tokRepr := fun W t => withS fun s => tokRepr_ { W with addr := fun _ => W.addr (W.tok t s).var } t } := fun q => noC (fun y => law.tokRepr W1 1201 c1 y) (fun y => q.tokRepr W1 1201 c1 y) (by decide +kernel)
/-- The repr() of the context -/
theorem tokRepr_wrong3 : ¬Law { fns with tokRepr := fun W t => tokRepr_ { W with tok := fun t s => { W.tok t s with var := (W.tok t s).ctx } } t } := fun q => noC (fun y => law.tokRepr W1 1201 c1 y) (fun y => q.tokRepr W1 1201 c1 y) (by decide +kernel)
/-- The context -/
theorem tokVar_wrong1 : ¬Law { fns with tokVar := fun W t => withS fun s => return (W.tok t s).ctx } := fun q => noC (fun y => law.tokVar W1 1200 c1 y) (fun y => q.tokVar W1 1200 c1 y) (by decide +kernel)
/-- The name of the variable -/
theorem tokVar_wrong2 : ¬Law { fns with tokVar := fun W t => withS fun s => return (W.var (W.tok t s).var s).name } := fun q => noC (fun y => law.tokVar W1 1200 c1 y) (fun y => q.tokVar W1 1200 c1 y) (by decide +kernel)
/-- The token -/
theorem tokVar_wrong3 : ¬Law { fns with tokVar := fun _ t => return t } := fun q => noC (fun y => law.tokVar W1 1200 c1 y) (fun y => q.tokVar W1 1200 c1 y) (by decide +kernel)
/-- None without an old value -/
theorem tokOld_wrong1 : ¬Law { fns with tokOld := fun W t => withS fun s => return (W.tok t s).old.getD W.H.none } := fun q => noC (fun y => law.tokOld W1 1204 c1 y) (fun y => q.tokOld W1 1204 c1 y) (by decide +kernel)
/-- The value now -/
theorem tokOld_wrong2 : ¬Law { fns with tokOld := fun W t => withS fun s => do let r ← withS fun s => return (W.var (W.tok t s).var s).cached; return r.getD W.missing } := fun q => noC (fun y => law.tokOld W1 1202 c1 y) (fun y => q.tokOld W1 1202 c1 y) (by decide +kernel)
/-- LookupError -/
theorem tokOld_wrong3 : ¬Law { fns with tokOld := fun W t => withS fun s => match (W.tok t s).old with | some x => return x | none => raiseObj W.H "LookupError" t } := fun q => noC (fun y => law.tokOld W1 1204 c1 y) (fun y => q.tokOld W1 1204 c1 y) (by decide +kernel)
/-- The variable -/
theorem tokEnter_wrong1 : ¬Law { fns with tokEnter := fun W t => withS fun s => return (W.tok t s).var } := fun q => noC (fun y => law.tokEnter W1 1200 c1 y) (fun y => q.tokEnter W1 1200 c1 y) (by decide +kernel)
/-- None -/
theorem tokEnter_wrong2 : ¬Law { fns with tokEnter := fun W _ => return W.H.none } := fun q => noC (fun y => law.tokEnter W1 1200 c1 y) (fun y => q.tokEnter W1 1200 c1 y) (by decide +kernel)
/-- The old value -/
theorem tokEnter_wrong3 : ¬Law { fns with tokEnter := fun W t => tokOld_ W t } := fun q => noC (fun y => law.tokEnter W1 1200 c1 y) (fun y => q.tokEnter W1 1200 c1 y) (by decide +kernel)
/-- True, which stops an exception -/
theorem tokExit_wrong1 : ¬Law { fns with tokExit := fun W t _ _ _ => withS fun s => do varReset_ W (W.tok t s).var t; return W.H.ofBool true } := fun q => noC (fun y => law.tokExit W1 1200 501 501 501 c1 y) (fun y => q.tokExit W1 1200 501 501 501 c1 y) (by decide +kernel)
/-- Nothing is done -/
theorem tokExit_wrong2 : ¬Law { fns with tokExit := fun W _ _ _ _ => return W.H.none } := fun q => noC (fun y => law.tokExit W1 1200 501 501 501 c1 y) (fun y => q.tokExit W1 1200 501 501 501 c1 y) (by decide +kernel)
/-- Nothing is put back after an exception -/
theorem tokExit_wrong3 : ¬Law { fns with tokExit := fun W t a b c => if a = W.H.none then tokExit_ W t a b c else return W.H.none } := fun q => noC (fun y => law.tokExit W1 1200 7 8 9 c1 y) (fun y => q.tokExit W1 1200 7 8 9 c1 y) (by decide +kernel)
/-- It counts as used -/
theorem newTok_wrong1 : ¬Law { fns with newTok := fun W c v o => make (W.newTok ⟨c, v, o, true⟩) } := fun q => noC (fun y => law.newTok W1 1001 1 (some 10) c1 y) (fun y => q.newTok W1 1001 1 (some 10) c1 y) (by decide +kernel)
/-- The old value is dropped -/
theorem newTok_wrong2 : ¬Law { fns with newTok := fun W c v _ => make (W.newTok ⟨c, v, none, false⟩) } := fun q => noC (fun y => law.newTok W1 1001 1 (some 10) c1 y) (fun y => q.newTok W1 1001 1 (some 10) c1 y) (by decide +kernel)
/-- Context and variable are exchanged -/
theorem newTok_wrong3 : ¬Law { fns with newTok := fun W c v o => make (W.newTok ⟨v, c, o, false⟩) } := fun q => noC (fun y => law.newTok W1 1001 1 (some 10) c1 y) (fun y => q.newTok W1 1001 1 (some 10) c1 y) (by decide +kernel)
/-- Another text -/
theorem missingRepr_wrong1 : ¬Law { fns with missingRepr := fun _ _ => return "MISSING" } := fun q => noC (fun y => law.missingRepr W1 901 c1 y) (fun y => q.missingRepr W1 901 c1 y) (by decide +kernel)
/-- The repr() of an object -/
theorem missingRepr_wrong2 : ¬Law { fns with missingRepr := fun W o => op (W.repr o) } := fun q => noC (fun y => law.missingRepr W1 901 c1 y) (fun y => q.missingRepr W1 901 c1 y) (by decide +kernel)
/-- The address is told -/
theorem missingRepr_wrong3 : ¬Law { fns with missingRepr := fun W o => return s!"<Token.MISSING at {ptrText (W.addr o)}>" } := fun q => noC (fun y => law.missingRepr W1 901 c1 y) (fun y => q.missingRepr W1 901 c1 y) (by decide +kernel)
/-- None -/
theorem getMissing_wrong1 : ¬Law { fns with getMissing := fun W => return W.H.none } := fun q => noC (fun y => law.getMissing W1 c1 y) (fun y => q.getMissing W1 c1 y) (by decide +kernel)
/-- NotImplemented -/
theorem getMissing_wrong2 : ¬Law { fns with getMissing := fun W => return W.H.notImpl } := fun q => noC (fun y => law.getMissing W1 c1 y) (fun y => q.getMissing W1 c1 y) (by decide +kernel)
/-- AttributeError -/
theorem getMissing_wrong3 : ¬Law { fns with getMissing := fun _ => fail "AttributeError" "MISSING" } := fun q => noC (fun y => law.getMissing W1 c1 y) (fun y => q.getMissing W1 c1 y) (by decide +kernel)
/-- The first exception ends it -/
theorem notify_wrong1 : ¬Law { fns with notify := fun W e x => withS fun s => op (W.callback ((W.watcher 0 s).getD W.H.none) e (x.getD W.H.none)) >>= fun _ => op (W.callback ((W.watcher 1 s).getD W.H.none) e (x.getD W.H.none)) } := fun q => noC (fun y => law.notify W1 1 "Py_CONTEXT_SWITCHED" (some 7) c1 y (by decide)) (fun y => q.notify W1 1 "Py_CONTEXT_SWITCHED" (some 7) c1 y (by decide)) (by decide +kernel)
/-- The exceptions are not told -/
theorem notify_wrong2 : ¬Law { fns with notify := fun W e x => notify_ { W with unraisable := fun _ _ _ s => s } e x } := fun q => noC (fun y => law.notify W1 1 "Py_CONTEXT_SWITCHED" (some 7) c1 y (by decide)) (fun y => q.notify W1 1 "Py_CONTEXT_SWITCHED" (some 7) c1 y (by decide)) (by decide +kernel)
/-- The object is dropped -/
theorem notify_wrong3 : ¬Law { fns with notify := fun W e _ => notify_ W e none } := fun q => noC (fun y => law.notify W1 1 "Py_CONTEXT_SWITCHED" (some 7) c1 y (by decide)) (fun y => q.notify W1 1 "Py_CONTEXT_SWITCHED" (some 7) c1 y (by decide)) (by decide +kernel)
/-- The event is always the switch -/
theorem notify_wrong4 : ¬Law { fns with notify := fun W _ x => notify_ W 1 x } := fun q => noC (fun y => law.notify W1 2 "?" (some 7) c1 y (by decide)) (fun y => q.notify W1 2 "?" (some 7) c1 y (by decide)) (by decide +kernel)
/-- The number behind the last one -/
theorem addWatcher_wrong1 : ¬Law { fns with addWatcher := fun W cb => do step (W.putWatcher 4 (some cb)); step (fun s => W.putBits (W.bits s ||| 16) s); return 4 } := fun q => noC (fun y => law.addWatcher W1 3005 c1 y) (fun y => q.addWatcher W1 3005 c1 y) (by decide +kernel)
/-- The watcher is not active -/
theorem addWatcher_wrong2 : ¬Law { fns with addWatcher := fun W cb => withS fun s => do let i ← addWatcher_ W cb; step (W.putBits (W.bits s - 4)); return i } := fun q => noC (fun y => law.addWatcher W1 3005 c1 y) (fun y => q.addWatcher W1 3005 c1 y) (by decide +kernel)
/-- The first one goes when all are taken -/
theorem addWatcher_wrong3 : ¬Law { fns with addWatcher := fun W cb => withS fun s => if (List.range 8).all (fun i => (W.watcher i s).isSome) = true then (do step (W.putWatcher 0 (some cb)); return 0) else addWatcher_ W cb } := fun q => noC (fun y => law.addWatcher W1 3005 c3 y) (fun y => q.addWatcher W1 3005 c3 y) (by decide +kernel)
/-- It stays active -/
theorem clearWatcher_wrong1 : ¬Law { fns with clearWatcher := fun W i => withS fun s => do clearWatcher_ W i; step (W.putBits (W.bits s)) } := fun q => noC (fun y => law.clearWatcher W1 1 c1 y) (fun y => q.clearWatcher W1 1 c1 y) (by decide +kernel)
/-- No watcher is active any more -/
theorem clearWatcher_wrong2 : ¬Law { fns with clearWatcher := fun W i => do clearWatcher_ W i; step (W.putBits 0) } := fun q => noC (fun y => law.clearWatcher W1 1 c1 y) (fun y => q.clearWatcher W1 1 c1 y) (by decide +kernel)
/-- Nothing for a number that is not taken -/
theorem clearWatcher_wrong3 : ¬Law { fns with clearWatcher := fun W i => withS fun s => if 0 ≤ i ∧ i < 8 ∧ (W.watcher i.toNat s).isNone then return () else clearWatcher_ W i } := fun q => noC (fun y => law.clearWatcher W1 2 c1 y) (fun y => q.clearWatcher W1 2 c1 y) (by decide +kernel)
/-- 8 is a number -/
theorem clearWatcher_wrong4 : ¬Law { fns with clearWatcher := fun W i => if i = 8 then fail "ValueError" "No context watcher set for ID 8" else clearWatcher_ W i } := fun q => noC (fun y => law.clearWatcher W1 8 c1 y) (fun y => q.clearWatcher W1 8 c1 y) (by decide +kernel)
/-- A failure is not told -/
theorem init_wrong1 : ¬Law { fns with init := fun W => do let _ ← init_ W; return none } := fun q => noC (fun y => law.init W2 c1 y) (fun y => q.init W2 c1 y) (by decide +kernel)
/-- Another name -/
theorem init_wrong2 : ¬Law { fns with init := fun W => init_ { W with setItem := fun d _ => W.setItem d "missing_" } } := fun q => noC (fun y => law.init W1 c1 y) (fun y => q.init W1 c1 y) (by decide +kernel)
/-- Another object -/
theorem init_wrong3 : ¬Law { fns with init := fun W => init_ { W with setItem := fun d k _ => W.setItem d k W.H.none } } := fun q => noC (fun y => law.init W1 c1 y) (fun y => q.init W1 c1 y) (by decide +kernel)
/-- Success is a failure -/
theorem init_wrong4 : ¬Law { fns with init := fun W => do let r ← init_ W; return some (r.getD "") } := fun q => noC (fun y => law.init W1 c1 y) (fun y => q.init W1 c1 y) (by decide +kernel)
/-- The switch has no name -/
theorem eventName_wrong1 : ¬Law { fns with eventName := fun _ => "?" } := fun q => absurd (q.eventName.1) (by decide +kernel)
/-- Each event is the switch -/
theorem eventName_wrong2 : ¬Law { fns with eventName := fun _ => "Py_CONTEXT_SWITCHED" } := fun q => absurd (q.eventName.2 2 (by decide)) (by decide +kernel)
/-- The event 0 is the switch -/
theorem eventName_wrong3 : ¬Law { fns with eventName := fun n => if n = 0 ∨ n = 1 then "Py_CONTEXT_SWITCHED" else "?" } := fun q => absurd (q.eventName.2 0 (by decide)) (by decide +kernel)
end PyLean.CoreLibs.Cvar
