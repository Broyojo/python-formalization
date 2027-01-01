import PyLean.CoreLibs.Gcl.Use

/-! Functions that the laws of Gcl refuse, each with one change. By Use.lean the law of a function gives its answer in the world W0; here one call of each shows another one. -/

namespace PyLean.CoreLibs.Gcl.Wrong
open PyLean.CoreLibs.Flp (Exc T cs)

abbrev L := List (Nat × Nat)
abbrev R := St Nat L
def note (a b : Nat) (s : R) : R := { s with out := s.out ++ [(a, b)] }
/-- The objects are numbers. The generator g (0 to 9) has the frame 100+g, the frame object 200+g and the code 400+g; 300+g is the room in the frame object. 110 to 112 are frames of functions, with others before them. -/
def W0 : World Nat L where
  none := 1000
  frameOf g := 100 + g
  data n := n + 100
  first _ := 3
  coroutine c := decide (c = 401 ∨ c = 403)
  kind g := if g = 1 ∨ g = 3 then 1 else if g = 6 then 2 else 0
  shared _ n := decide (n ≠ 201 ∧ n ≠ 211)
  unit _ c _ := if c = 402 ∨ c = 408 then (128, 9) else if c = 403 then (128, 3) else if c = 406 then (201, 1) else (30, 8)
  noTools _ f := decide (f ≠ 109)
  makeObject f s := if f = 123 then (.error (.out 8), note 1 f s) else (.ok 230, note 1 f s)
  warn g s := note 2 g s
  closeIter y s := if y = some 53 then (.error (.out 7), note 3 (y.getD 0) s) else (.ok (), note 3 (y.getD 0) s)
  send g e s := (if g = 6 then .next 60 else if g = 9 then .err none else if g = 7 then .ret 61 else .err e, note (match e with | some (.msg ..) => 4 | some (.out k) => k * 10 | _ => 5) g s)
  isExit e := match e with | .msg .. => true | _ => false
def s0 : R where
  ifr f := match f with
    | 100 => ⟨1, 400, some 90, some 91, none, none, [some 21, none, some 22], some 2, 1, some 200, []⟩
    | 101 => ⟨1, 401, some 90, some 91, none, some 92, [some 21, some 23], some 2, 1, some 201, []⟩
    | 102 => ⟨1, 402, some 90, some 91, none, none, [some 21, some 51, some 52], some 3, 8, some 202, []⟩
    | 103 => ⟨1, 403, some 90, some 91, none, none, [some 21, some 53, none], some 3, 8, none, []⟩
    | 108 => ⟨1, 408, some 90, some 91, none, none, [some 21, some 53, none], some 3, 8, none, []⟩
    | 110 => ⟨0, 410, some 90, some 91, none, none, [some 24], some 1, 9, some 210, [120, 121]⟩
    | 111 => ⟨0, 410, some 90, some 91, none, none, [some 24], some 1, 9, some 211, [122]⟩
    | 112 => ⟨0, 410, some 90, some 91, none, none, [some 24], some 1, 2, some 212, [123, 121]⟩
    | 120 => ⟨3, 410, none, none, none, none, [], some 0, 9, none, []⟩
    | 121 => ⟨0, 410, none, none, none, none, [], some 0, 9, some 221, []⟩
    | 122 => ⟨0, 410, none, none, none, none, [], some 0, 9, none, []⟩
    | 123 => ⟨0, 410, none, none, none, none, [], some 0, 9, none, []⟩
    | f => ⟨1, f + 300, some 90, some 91, none, none, [some 25, some 54, none, none], some 3, 8, none, []⟩
  objs o := ⟨o - 100, none, false⟩
  gens g := ⟨[0, 0, 1, 2, 4, 5, 1, 1, 2, 1].getD g 5, if g = 2 then some 70 else none⟩
  prof := some 100
  seq := 5
  out := []
/-- What is compared of a state -/
structure Seen where
  ifr : List (IFr Nat)
  objs : List (FObj Nat)
  gens : List (Gen Nat)
  prof : Option Nat × UInt64
  out : L
  dropped : List Nat
  deriving DecidableEq
def st (s : R) : Seen := ⟨[100, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 300, 302, 310, 311, 312].map s.ifr, [200, 201, 202, 210, 211, 212].map s.objs, (List.range 10).map s.gens, (s.prof, s.seq), s.out, s.dropped⟩
deriving instance DecidableEq for Except
theorem apart (g o : Nat) (n : g < 10) (h : 200 ≤ o) : W0.data o ≠ W0.frameOf g := by show o + 100 ≠ 100 + g; omega
theorem state {a b : R} (h : a = b) (n : st a ≠ st b) : False := n (congrArg st h)
theorem differ {α : Type} {a b : α × R} (h : a = b) (n : (a.1, st a.2) ≠ (b.1, st b.2)) : False := n (by rw [h])
/-- The same world with the room for a frame at a distance that no generator's frame has -/
def W1 : World Nat L := { W0 with frameOf := fun g => 100 + g % 10, data := fun n => 300 + n }
theorem far (g : Nat) : ∀ o, W1.data o ≠ W1.frameOf g := fun o => by show 300 + o ≠ 100 + g % 10; omega
def s1 : R := { s0 with ifr := fun f => if 300 ≤ f then { s0.ifr 0 with fast := [none, some 80, some 81, none] } else s0.ifr f }
def st1 (s : R) : Seen := { st s with ifr := (st s).ifr ++ [500, 502].map s.ifr }
theorem state1 {a b : R} (h : a = b) (n : st1 a ≠ st1 b) : False := n (congrArg st1 h)
theorem differ1 {α : Type} {a b : α × R} (h : a = b) (n : (a.1, st1 a.2) ≠ (b.1, st1 b.2)) : False := n (by rw [h])

/-! ### _PyFrame_ClearLocals(): stackpointer stays; f_locals stays; only the first place; the places above stackpointer too; NULL is written into the places, as the entry said before; from the bottom up; the reference to f_locals is not given up -/
theorem clearLocals_wrong1 : ¬Law { fns with clearLocals := fun f s => (clearLocals_ f s).onFrame f fun r => { r with sp := (s.ifr f).sp } } := fun q => state (clearLocals_det q 101 s0) (by decide +kernel)
theorem clearLocals_wrong2 : ¬Law { fns with clearLocals := fun f s => { clearLocals_ f s with ifr := fun x => if x = f then { s.ifr f with sp := some 0 } else s.ifr x } } := fun q => state (clearLocals_det q 101 s0) (by decide +kernel)
theorem clearLocals_wrong3 : ¬Law { fns with clearLocals := fun f s => { clearLocals_ f s with dropped := dropLoop_ (s.ifr f).fast 1 s.dropped ++ (s.ifr f).locals.toList } } := fun q => state (clearLocals_det q 101 s0) (by decide +kernel)
theorem clearLocals_wrong4 : ¬Law { fns with clearLocals := fun f s => { clearLocals_ f s with dropped := dropLoop_ (s.ifr f).fast (s.ifr f).fast.length s.dropped ++ (s.ifr f).locals.toList } } := fun q => state (clearLocals_det q 100 s0) (by decide +kernel)
theorem clearLocals_wrong5 : ¬Law { fns with clearLocals := fun f s => (clearLocals_ f s).onFrame f fun r => { r with fast := r.fast.map fun _ => none } } := fun q => state (clearLocals_det q 101 s0) (by decide +kernel)
theorem clearLocals_wrong6 : ¬Law { fns with clearLocals := fun f s => { clearLocals_ f s with dropped := s.dropped ++ ((s.ifr f).fast.take ((s.ifr f).sp.getD 0)).filterMap id ++ (s.ifr f).locals.toList } } := fun q => state (clearLocals_det q 101 s0) (by decide +kernel)
theorem clearLocals_wrong7 : ¬Law { fns with clearLocals := fun f s => { clearLocals_ f s with dropped := dropLoop_ (s.ifr f).fast ((s.ifr f).sp.getD 0) s.dropped } } := fun q => state (clearLocals_det q 101 s0) (by decide +kernel)

/-! ### take_ownership(): f_back left out; the interpreter's frame as f_back; the owner stays; the instruction stays in front of the code; the object is not tracked; the variables are not taken; f_back of a frame whose object cannot be made taken from the next one -/
theorem takeOwnership_wrong1 : ¬Law { fns with takeOwnership := fun W o f s => link_ W o [] (copyIn_ W o f s) } := fun q => state1 (takeOwnership_det q W1 210 110 s1 (by decide)) (by decide +kernel)
theorem takeOwnership_wrong2 : ¬Law { fns with takeOwnership := fun W o f s => let s := copyIn_ W o f s; match (s.ifr f).prev with | [] => link_ W o [] s | p :: _ => (match frameObject_ W p s with | (.ok b, s) => s.onObj o fun q => { q with back := some b } | (.error _, s) => s).onObj o fun q => { q with tracked := true } } := fun q => state1 (takeOwnership_det q W1 210 110 s1 (by decide)) (by decide +kernel)
theorem takeOwnership_wrong3 : ¬Law { fns with takeOwnership := fun W o f s => (takeOwnership_ W o f s).onFrame (W.data o) fun r => { r with owner := (s.ifr f).owner } } := fun q => state1 (takeOwnership_det q W1 200 100 s1 (by decide)) (by decide +kernel)
theorem takeOwnership_wrong4 : ¬Law { fns with takeOwnership := fun W o f s => (takeOwnership_ W o f s).onFrame (W.data o) fun r => { r with lasti := (s.ifr f).lasti } } := fun q => state1 (takeOwnership_det q W1 200 100 s1 (by decide)) (by decide +kernel)
theorem takeOwnership_wrong5 : ¬Law { fns with takeOwnership := fun W o f s => (takeOwnership_ W o f s).onObj o fun r => { r with tracked := false } } := fun q => state1 (takeOwnership_det q W1 200 100 s1 (by decide)) (by decide +kernel)
theorem takeOwnership_wrong6 : ¬Law { fns with takeOwnership := fun W o f s => clearLocals_ (W.data o) (takeOwnership_ W o f s) } := fun q => state1 (takeOwnership_det q W1 200 100 s1 (by decide)) (by decide +kernel)
theorem takeOwnership_wrong7 : ¬Law { fns with takeOwnership := fun W o f s => link_ W o ((s.ifr f).prev.drop 1) (copyIn_ W o f s) } := fun q => state (takeOwnership_det q W0 212 112 s0 (by decide)) (by decide +kernel)

/-! ### _PyFrame_ClearExceptCode(): the frame always emptied; always given to the object; the object stays with the frame; the function stays; the function is given up before the variables -/
theorem clearExceptCode_wrong1 : ¬Law { fns with clearExceptCode := fun _ f s => (clearLocals_ f s).onFrame f fun r => { r with obj := none, func := none } } := fun q => state1 (clearExceptCode_det q W1 100 s1 (far 0)) (by decide +kernel)
theorem clearExceptCode_wrong2 : ¬Law { fns with clearExceptCode := fun W f s => match (s.ifr f).obj with | some o => takeOwnership_ W o f (s.onFrame f fun r => { r with obj := none }) | none => clearExceptCode_ W f s } := fun q => state1 (clearExceptCode_det q W1 101 s1 (far 1)) (by decide +kernel)
theorem clearExceptCode_wrong3 : ¬Law { fns with clearExceptCode := fun W f s => (clearExceptCode_ W f s).onFrame f fun r => { r with obj := (s.ifr f).obj } } := fun q => state1 (clearExceptCode_det q W1 100 s1 (far 0)) (by decide +kernel)
theorem clearExceptCode_wrong4 : ¬Law { fns with clearExceptCode := fun W f s => (clearExceptCode_ W f s).onFrame f fun r => { r with func := (s.ifr f).func } } := fun q => state1 (clearExceptCode_det q W1 101 s1 (far 1)) (by decide +kernel)
theorem clearExceptCode_wrong5 : ¬Law { fns with clearExceptCode := fun W f s => match (s.ifr f).obj with | none => clearLocals_ f (dropFunc_ f s) | some _ => clearExceptCode_ W f s } := fun q => state1 (clearExceptCode_det q W1 103 s1 (far 3)) (by decide +kernel)

/-! ### gen_clear_frame(): the variables dropped though someone holds the frame object, as the entry said before; nothing dropped; the exception state stays; the profiler's note stays; the frame before stays -/
theorem clearFrame_wrong1 : ¬Law { fns with clearFrame := fun W g s => clearFrame_ W g (s.onFrame (W.frameOf g) fun r => { r with obj := none }) } := fun q => state1 (clearFrame_det q W1 0 s1 (far 0)) (by decide +kernel)
theorem clearFrame_wrong2 : ¬Law { fns with clearFrame := fun _ g s => s.onGen g fun q => { q with exc := none } } := fun q => state1 (clearFrame_det q W1 1 s1 (far 1)) (by decide +kernel)
theorem clearFrame_wrong3 : ¬Law { fns with clearFrame := fun W g s => (clearFrame_ W g s).onGen g fun q => { q with exc := (s.gens g).exc } } := fun q => state1 (clearFrame_det q W1 2 s1 (far 2)) (by decide +kernel)
theorem clearFrame_wrong4 : ¬Law { fns with clearFrame := fun W g s => { clearFrame_ W g s with prof := s.prof, seq := s.seq } } := fun q => state1 (clearFrame_det q W1 0 s1 (far 0)) (by decide +kernel)
theorem clearFrame_wrong5 : ¬Law { fns with clearFrame := fun W g s => clearExceptCode_ W (W.frameOf g) s } := fun q => state1 (clearFrame_det q W1 0 s1 (far 0)) (by decide +kernel)

/-! ### _PyGen_ClearFrame(): the variables dropped always; no warning for a coroutine; a warning for each; the warning in front of the new state; a suspended one cleared; the text for an executing one -/
theorem genClear_wrong1 : ¬Law { fns with genClear := fun W g s => genClear_ W g (s.onFrame (W.frameOf g) fun r => { r with obj := none }) } := fun q => differ1 (genClear_det q W1 0 s1 (far 0) (by decide)) (by decide +kernel)
theorem genClear_wrong2 : ¬Law { fns with genClear := fun W g s => genClear_ { W with coroutine := fun _ => false } g s } := fun q => differ1 (genClear_det q W1 1 s1 (far 1) (by decide)) (by decide +kernel)
theorem genClear_wrong3 : ¬Law { fns with genClear := fun W g s => genClear_ { W with coroutine := fun _ => true } g s } := fun q => differ1 (genClear_det q W1 0 s1 (far 0) (by decide)) (by decide +kernel)
def W2 : World Nat L := { W1 with warn := fun g s => note 2 (s.gens g).state s }
theorem genClear_wrong4 : ¬Law { fns with genClear := fun W g s => if (s.gens g).state = 0 ∧ W.coroutine (s.ifr (W.frameOf g)).code = true then (.ok (), clearFrame_ W g ((W.warn g s).onGen g fun q => { q with state := 5 })) else genClear_ W g s } := fun q => differ1 (genClear_det q W2 1 s1 (far 1) (by decide)) (by decide +kernel)
theorem genClear_wrong5 : ¬Law { fns with genClear := fun W g s => if (s.gens g).state = 1 then (.ok (), clearFrame_ W g (closed g s)) else genClear_ W g s } := fun q => differ1 (genClear_det q W1 2 s1 (far 2) (by decide)) (by decide +kernel)
theorem genClear_wrong6 : ¬Law { fns with genClear := fun W g s => if (s.gens g).state = 2 then (.error (.msg "RuntimeError" (cs "cannot clear an executing frame")), s) else genClear_ W g s } := fun q => differ1 (genClear_det q W1 3 s1 (far 3) (by decide)) (by decide +kernel)

/-! ### gen_close(): the variables dropped always; the warning for a coroutine; a running one closed; the exception of the sub-iterator lost; the sub-iterator not closed; the quick way not taken; taken without a look at the tools or at the bit; a yield taken as the end; the text for another kind -/
theorem close_wrong1 : ¬Law { fns with close := fun W g s => close_ W g (s.onFrame (W.frameOf g) fun r => { r with obj := none }) } := fun q => differ1 (close_det q W1 2 s1 (far 2) (by decide)) (by decide +kernel)
theorem close_wrong2 : ¬Law { fns with close := fun W g s => if (s.gens g).state = 0 ∧ W.coroutine (s.ifr (W.frameOf g)).code = true then close_ W g (W.warn g s) else close_ W g s } := fun q => differ1 (close_det q W1 1 s1 (far 1) (by decide)) (by decide +kernel)
theorem close_wrong3 : ¬Law { fns with close := fun W g s => if (s.gens g).state = 4 then (.value W.none none, clearFrame_ W g (closed g s)) else close_ W g s } := fun q => differ1 (close_det q W1 4 s1 (far 4) (by decide)) (by decide +kernel)
theorem close_wrong4 : ¬Law { fns with close := fun W g s => close_ { W with closeIter := fun y s => (.ok (), (W.closeIter y s).2) } g s } := fun q => differ1 (close_det q W1 3 s1 (far 3) (by decide)) (by decide +kernel)
theorem close_wrong5 : ¬Law { fns with close := fun W g s => if (s.gens g).state = 2 then closeRest_ W g none (s.onGen g fun q => { q with state := 4 }) else close_ W g s } := fun q => differ1 (close_det q W1 8 s1 (far 8) (by decide)) (by decide +kernel)
theorem close_wrong6 : ¬Law { fns with close := fun W g s => close_ { W with noTools := fun _ _ => false } g s } := fun q => differ1 (close_det q W1 2 s1 (far 2) (by decide)) (by decide +kernel)
theorem close_wrong7 : ¬Law { fns with close := fun W g s => close_ { W with unit := fun _ _ _ => (128, 8) } g s } := fun q => differ1 (close_det q W1 6 s1 (far 6) (by decide)) (by decide +kernel)
theorem close_wrong8 : ¬Law { fns with close := fun W g s => match close_ W g s with | (.null (some (.msg "RuntimeError" _)), s) => (.value W.none none, s) | y => y } := fun q => differ1 (close_det q W1 6 s1 (far 6) (by decide)) (by decide +kernel)
theorem close_wrong9 : ¬Law { fns with close := fun W g s => close_ { W with kind := fun _ => 0 } g s } := fun q => differ1 (close_det q W1 6 s1 (far 6) (by decide)) (by decide +kernel)
theorem close_wrong10 : ¬Law { fns with close := fun W g s => close_ { W with closeIter := fun _ s => W.closeIter ((s.ifr (W.frameOf g)).fast.getD ((s.ifr (W.frameOf g)).sp.getD 0 - 1) none) s } g s } := fun q => differ1 (close_det q W1 3 s1 (far 3) (by decide)) (by decide +kernel)
end PyLean.CoreLibs.Gcl.Wrong
