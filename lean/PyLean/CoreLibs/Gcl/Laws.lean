import PyLean.CoreLibs.Gcl.Model

/-! What a cleared generator leaves (Objects/genobject.c, Python/frame.c, CPython 3.15.2). Each law is for every world, generator, frame and state. -/

namespace PyLean.CoreLibs.Gcl
open PyLean.CoreLibs.Flp (Exc T cs)

variable {O S : Type} [DecidableEq O]
section
variable (W : World O S)
/-- The references that the frame r holds in its places below stackpointer, from the top down, and then f_locals. A place with NULL has none. -/
def refs (r : IFr O) : List O := (r.fast.take (r.sp.getD 0)).reverse.filterMap id ++ r.locals.toList
/-- s' is s behind the loss of the variables and of the value stack of the frame f: their references are given up and stackpointer stands at the first place. The memory of the places stays as it was. -/
def Lost (f : O) (s s' : St O S) : Prop := s' = { s.onFrame f (fun r => { r with sp := some 0, locals := none }) with dropped := s.dropped ++ refs (s.ifr f) }
/-- The places below stackpointer of r are now in the memory l of another frame, whose other places are as before. -/
def Taken (r : IFr O) (old l : List (Option O)) : Prop := l.length = old.length ∧ ∀ j, j < l.length → (j < r.sp.getD 0 → l[j]? = some (r.fast.getD j none)) ∧ (r.sp.getD 0 ≤ j → l[j]? = old[j]?)
/-- A frame that is not shown to Python -/
def Unshown (r : IFr O) : Prop := 3 ≤ r.owner ∨ (r.owner ≠ 1 ∧ r.lasti < W.first r.code)
/-- The frame object o has the frame r in its own memory, with places l: it is the owner, no frame stands before it, and the instruction is not in front of the first traceable one. -/
def held (r : IFr O) (l : List (Option O)) : IFr O := { r with owner := 2, prev := [], fast := l, sp := some (r.sp.getD 0), lasti := if r.lasti < W.first r.code then W.first r.code + 1 else r.lasti }
/-- s' is s after the frame object o has taken the frame f, but for f_back and the tracking. -/
def Moved (o f : O) (s s' : St O S) : Prop := ∃ l, Taken (s.ifr f) (s.ifr (W.data o)).fast l ∧
  s' = (s.onFrame (W.data o) fun _ => held W (s.ifr f) l).onObj o fun q => { q with frame := W.data o }
/-- The frame object of an interpreter frame: the one that it has, or a new one -/
def objectOf (f : O) (s : St O S) : Except (Exc O) O × St O S := match (s.ifr f).obj with | some b => (.ok b, s) | none => W.makeObject f s
/-- f_back becomes the frame object of the first frame before f that is shown, when there is one and its object can be made. -/
def Linked (o : O) (prev : List O) (s s' : St O S) : Prop :=
  ((∀ p ∈ prev, Unshown W (s.ifr p)) → s' = s.onObj o fun q => { q with tracked := true }) ∧
  ∀ l1 p l2, prev = l1 ++ p :: l2 → (∀ x ∈ l1, Unshown W (s.ifr x)) → ¬Unshown W (s.ifr p) →
    (∀ b s1, objectOf W p s = (.ok b, s1) → s' = s1.onObj o fun q => { q with back := some b, tracked := true }) ∧ ∀ e s1, objectOf W p s = (.error e, s1) → s' = s1.onObj o fun q => { q with tracked := true }
/-- s' is s after the frame of a generator has been cleared. When the frame object is referenced elsewhere it gets the frame, with the variables, and is tracked; its f_back stays. Else the references of the variables, of the value stack, of f_locals and of the function are given up. In both cases the generator's own frame has no frame object. -/
def Cleared (f : O) (s s' : St O S) : Prop :=
  let bare := s.onFrame f fun r => { r with obj := none, prev := [] }
  (∀ o, (s.ifr f).obj = some o → W.shared s.out o = true → ∃ l, Taken (bare.ifr f) (bare.ifr (W.data o)).fast l ∧
    s' = (bare.onFrame (W.data o) fun _ => held W (bare.ifr f) l).onObj o fun q => { q with frame := W.data o, tracked := true }) ∧
  ((∀ o, (s.ifr f).obj = some o → W.shared s.out o = false) →
    s' = { bare.onFrame f (fun r => { r with sp := some 0, locals := none, func := none }) with dropped := s.dropped ++ refs (s.ifr f) ++ (s.ifr f).func.toList })
/-- The profiler's note of the last frame goes on to the frame before f. -/
def passed (f : O) (s : St O S) : St O S := if s.prof = some f then { s with prof := (s.ifr f).prev[0]?, seq := s.seq + 1 } else s
/-- s' is s after gen_clear_frame() of the generator g. -/
def Gone (g : O) (s s' : St O S) : Prop := ∃ s1, Cleared W (W.frameOf g) (passed (W.frameOf g) s) s1 ∧ s' = s1.onGen g fun q => { q with exc := none }
def closed (g : O) (s : St O S) : St O S := s.onGen g fun q => { q with state := 5 }
/-- The generator stands at a RESUME whose oparg has the bit 8 (only the outermost handler is around it), and no tool watches the unwinding. -/
def Quick (g : O) (s : St O S) : Prop := let r := s.ifr (W.frameOf g); let u := W.unit s.out r.code r.lasti
  (u.1 = 128 ∨ u.1 = 200 ∨ u.1 = 201 ∨ u.1 = 244) ∧ u.2.testBit 3 = true ∧ W.noTools s.out (W.frameOf g) = true
/-- The answer of close() from what the generator does with the exception that is thrown in -/
def Answer (g : O) (y : Send O × St O S) (z : Ans O × St O S) : Prop :=
  (∀ v, y.1 = .ret v → z = (.value v none, y.2)) ∧
  (∀ v, y.1 = .next v → z = (.null (some (.msg "RuntimeError" (cs (match W.kind g with | 1 => "coroutine ignored GeneratorExit" | 2 => "async generator ignored GeneratorExit" | _ => "generator ignored GeneratorExit")))), y.2)) ∧
  (y.1 = .err none → z = (.null none, y.2)) ∧
  ∀ e, y.1 = .err (some e) → (W.isExit e = true → z = (.value W.none none, y.2)) ∧ (W.isExit e = false → z = (.null (some e), y.2))
/-- close() of a suspended generator, which is executing now, with the exception that the closing of its sub-iterator has left -/
def Closing (g : O) (err : Option (Exc O)) (s : St O S) (z : Ans O × St O S) : Prop :=
  (Quick W g s → z.1 = .value W.none err ∧ Gone W g (closed g s) z.2) ∧
  (¬Quick W g s → Answer W g (W.send g (some (err.getD (.msg "GeneratorExit" []))) s) z)
end

structure Fns where
  clearLocals : ∀ {O S : Type} [DecidableEq O], O → St O S → St O S
  takeOwnership : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → St O S
  clearExceptCode : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → St O S
  clearFrame : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → St O S
  genClear : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Except (Exc O) Unit × St O S
  close : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Ans O × St O S
def fns : Fns where
  clearLocals f s := clearLocals_ f s
  takeOwnership W := takeOwnership_ W
  clearExceptCode W := clearExceptCode_ W
  clearFrame W := clearFrame_ W
  genClear W := genClear_ W
  close W := close_ W

structure Law (F : Fns) : Prop where
  clearLocals : ∀ {O S : Type} [DecidableEq O] (f : O) (s : St O S), Lost f s (F.clearLocals f s)
  takeOwnership : ∀ {O S : Type} [DecidableEq O] (W : World O S) o f s, W.data o ≠ f → ∃ s1, Moved W o f s s1 ∧ Linked W o (s.ifr f).prev s1 (F.takeOwnership W o f s)
  clearExceptCode : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, let bare := s.onFrame f fun r => { r with obj := none }
    (∀ o, (s.ifr f).obj = some o → W.shared s.out o = true → F.clearExceptCode W f s = F.takeOwnership W o f bare) ∧
    ((∀ o, (s.ifr f).obj = some o → W.shared s.out o = false) →
      F.clearExceptCode W f s = { bare.onFrame f (fun r => { r with sp := some 0, locals := none, func := none }) with dropped := s.dropped ++ refs (s.ifr f) ++ (s.ifr f).func.toList })
  clearFrame : ∀ {O S : Type} [DecidableEq O] (W : World O S) g s, (∀ o, W.data o ≠ W.frameOf g) → Gone W g s (F.clearFrame W g s)
  genClear : ∀ {O S : Type} [DecidableEq O] (W : World O S) g s, (∀ o, W.data o ≠ W.frameOf g) →
    ((s.gens g).state = 5 → F.genClear W g s = (.ok (), s)) ∧
    ((s.gens g).state = 4 → F.genClear W g s = (.error (.msg "RuntimeError" (cs "cannot clear an executing frame")), s)) ∧
    ((s.gens g).state = 1 ∨ (s.gens g).state = 2 ∨ (s.gens g).state = 3 → F.genClear W g s = (.error (.msg "RuntimeError" (cs "cannot clear an suspended frame")), s)) ∧
    ((s.gens g).state = 0 → ∃ s1, F.genClear W g s = (.ok (), s1) ∧
      (W.coroutine (s.ifr (W.frameOf g)).code = true → Gone W g (W.warn g (closed g s)) s1) ∧ (W.coroutine (s.ifr (W.frameOf g)).code = false → Gone W g (closed g s) s1))
  close : ∀ {O S : Type} [DecidableEq O] (W : World O S) g s, (∀ o, W.data o ≠ W.frameOf g) →
    ((s.gens g).state = 0 → ∃ s1, F.close W g s = (.value W.none none, s1) ∧ Gone W g (closed g s) s1) ∧
    ((s.gens g).state = 5 → F.close W g s = (.value W.none none, s)) ∧
    ((s.gens g).state = 4 → F.close W g s = (.null (some (.msg "ValueError" (cs (match W.kind g with | 1 => "coroutine already executing" | 2 => "async generator already executing" | _ => "generator already executing")))), s)) ∧
    let run := s.onGen g fun q => { q with state := 4 }
    let r := s.ifr (W.frameOf g)
    ((s.gens g).state = 1 ∨ (s.gens g).state = 3 → Closing W g none run (F.close W g s)) ∧
    ((s.gens g).state = 2 → (∀ s1, W.closeIter (r.fast.getD (r.sp.getD 0 - 2) none) run = (.ok (), s1) → Closing W g none s1 (F.close W g s)) ∧
      ∀ e s1, W.closeIter (r.fast.getD (r.sp.getD 0 - 2) none) run = (.error e, s1) → Closing W g (some e) s1 (F.close W g s))
end PyLean.CoreLibs.Gcl
