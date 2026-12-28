import PyLean.TextLibs.Bd.Demo

/-! Wrong functions for the laws of Bd/Demo.lean, and the statements of the entries -/

namespace PyLean.TextLibs.Bd.Demo

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Bd

/-- sys.stdout and what is written, with the file; the text "bad" cannot be written. -/
abbrev O := Std × List (Nat × T)
def io0 : IO O := { std := fun s => s.2.1, wr := fun f t s => if t = cs "bad" then (.error ⟨"OSError", []⟩, s) else (.ok (), (s.1, s.2.1, s.2.2 ++ [(f, t)])) }
def seen {α : Type} (r : Res O α) : Bool × List (Nat × T) := (match r.1 with | .ok _ => true | .error _ => false, r.2.2.2)
def wd : W := { fr := fun _ => { line := 1, code := ⟨cs "/d/../a", [], 1, false, []⟩ }, cwd := cs "/", files := fun f => if f = cs "/a" then [cs "  x\n"] else [], breaks := [], quitting := true }
def sd : S O := (wd, .file 1, [])
def b0 : BP := { file := cs "/a", line := 3, number := 1 }

def okT : Except E T → Bool | .ok _ => true | .error _ => false
theorem okT_yes {r : Except E T} (h : okT r = true) : ∃ t, r = .ok t := by cases r with | ok t => exact ⟨t, rfl⟩ | error e => cases h
theorem okT_no {r : Except E T} (h : okT r = false) : ∃ e, r = .error e := by cases r with | ok t => cases h | error e => exact ⟨e, rfl⟩
def clsOf {α β : Type} (r : Except E α × β) : String := match r.1 with | .error e => e.cls | .ok _ => ""
theorem bpp_wrong (p : IO O → BP → Option Nat → S O → Res O Unit) (out : Option Nat) (h : seen (p io0 b0 out sd) ≠ seen (bpprint io0 b0 out sd)) : ¬BpprintLaw p := fun L => h (by
  obtain ⟨t, ht⟩ : ∃ t, bpformat b0 = .ok t := okT_yes (by decide +kernel)
  have go : ∀ f, out = some f ∨ out = none ∧ io0.std sd = .file f → p io0 b0 out sd = bpprint io0 b0 out sd := fun f hf => says_only (((L io0 b0 out sd).2.2 _ ht).2 f hf) (((bpprintLaw_proven io0 b0 out sd).2.2 _ ht).2 f hf)
  cases out with
  | none => rw [go 1 (.inr ⟨rfl, rfl⟩)]
  | some f => rw [go f (.inl rfl)])
/-- The file given is not looked at -/
theorem bpp_wrong1 : ¬BpprintLaw (fun (io : IO O) b _ s => bpprint io b none s) := bpp_wrong _ (some 2) (by decide +kernel)
/-- No line end -/
theorem bpp_wrong2 : ¬BpprintLaw (fun (io : IO O) b out s => match bpformat b with | .error e => (.error e, s) | .ok t => match out with | some f => io.wr f t s | none => bpprint io b none s) := bpp_wrong _ (some 2) (by decide +kernel)
/-- A deleted sys.stdout is found by print only -/
theorem bpp_wrong3 : ¬BpprintLaw (fun (io : IO O) b out s => match bpformat b with | .error e => (.error e, s) | .ok t => print io [pure' t] out s) := fun L => by
  have := congrArg (fun r => match r.1 with | .error e => e.cls | .ok _ => "") ((L io0 b0 none (wd, .lost, [])).1 rfl rfl); revert this; decide +kernel
/-- Nothing is made for a sys.stdout that is None, so that a long number does not matter -/
theorem bpp_wrong4 : ¬BpprintLaw (fun (io : IO O) b out s => if out = none ∧ io.std s = .none then (.ok (), s) else bpprint io b out s) := fun L => by
  obtain ⟨e, he⟩ : ∃ e, bpformat { b0 with line := 10 ^ 4300 } = .error e := okT_no (by decide +kernel)
  have := congrArg seen ((L io0 { b0 with line := 10 ^ 4300 } none (wd, .none, [])).2.1 e he (.inr (by decide)))
  have h2 : seen (if (none : Option Nat) = none ∧ io0.std (wd, Std.none, []) = .none then ((.ok () : Except E Unit), ((wd, .none, []) : S O)) else bpprint io0 { b0 with line := 10 ^ 4300 } none (wd, .none, [])) = (true, []) := by rw [if_pos ⟨rfl, rfl⟩]; rfl
  exact Bool.noConfusion (congrArg Prod.fst (h2.symm.trans this))

/-- An exc_info whose text cannot be written -/
def badS : Str O := pure' (cs "bad")
abbrev UE := IO O → Option Nat → Str O → S O → Res O Unit
abbrev UL := IO O → Nat → S O → Res O Unit
/-- A name that is empty stays so -/
theorem tdb_wrong1 : ¬TdbLaw (σ := O) (fun io f a s => print io [pure' (cs "+++ call"), pure' (s.1.fr f).code.name, a] none s) userLine userReturn userException := fun L => by
  obtain ⟨n, h1, h2⟩ := (L io0 0 (pure' []) sd).1; obtain ⟨n', h3, h4⟩ := (tdbLaw_proven io0 0 (pure' []) sd).1
  rcases h1 with ⟨a, _⟩ | ⟨_, a⟩
  · exact a rfl
  rcases h3 with ⟨b, _⟩ | ⟨_, b⟩
  · exact b rfl
  subst a; subst b
  have := congrArg seen (std_only h2 h4); revert this; decide +kernel
theorem stripped_x {l : T} (h : Stripped (cs "  x\n") l) : l = cs "x" := by
  obtain ⟨a, b, e, h1, h2⟩ := h
  have all : ∀ i ≤ 4, ∀ j ≤ 4, (∀ c ∈ (cs "  x\n").take i ++ ((cs "  x\n").drop i).drop j, UnicodeObj.isSpace c = true) → (∀ c ∈ (((cs "  x\n").drop i).take j).head?.toList ++ (((cs "  x\n").drop i).take j).getLast?.toList, UnicodeObj.isSpace c = false) → ((cs "  x\n").drop i).take j = cs "x" := by decide +kernel
  have n := congrArg List.length e
  rw [List.length_append, List.length_append] at n
  have n : 4 = a.length + l.length + b.length := n
  have k := all a.length (by omega) l.length (by omega)
  have e1 : (cs "  x\n").take a.length = a := by rw [e, List.append_assoc, List.take_left]
  have e2 : (cs "  x\n").drop a.length = l ++ b := by rw [e, List.append_assoc, List.drop_left]
  rw [e1, e2, List.take_left, List.drop_left] at k
  refine k h1 fun c hc => h2 c ?_
  rcases List.mem_append.1 hc with hc | hc
  · exact .inl (Option.mem_toList.1 hc)
  · exact .inr (Option.mem_toList.1 hc)
theorem ul_wrong (p : UL) (h : seen (p io0 0 sd) ≠ seen (userLine io0 0 sd)) : ¬TdbLaw (σ := O) userCall p userReturn userException := fun L => h (by
  obtain ⟨n, fn, w1, l, a1, a2, a3, a4⟩ := (L io0 0 (pure' []) sd).2.1
  have e1 : n = cs "???" := by rcases a1 with ⟨a, _⟩ | ⟨_, a⟩; exact absurd rfl a; exact a
  subst e1
  have c : canonic (sd.1.fr 0).code.file sd.1 = (cs "/a", (canonic (cs "/d/../a") wd).2) := Prod.ext (by decide +kernel) rfl
  rw [c] at a2; cases a2
  have g : getline (cs "/a") (sd.1.fr 0).line sd.1 = cs "  x\n" := by decide +kernel
  rw [g] at a3
  have e2 : l = cs "x" := stripped_x a3
  subst e2
  obtain ⟨n, fn, w1, l, b1, b2, b3, b4⟩ := (tdbLaw_proven io0 0 (pure' []) sd).2.1
  have e1 : n = cs "???" := by rcases b1 with ⟨a, _⟩ | ⟨_, a⟩; exact absurd rfl a; exact a
  subst e1
  rw [c] at b2; cases b2; rw [g] at b3
  have e2 : l = cs "x" := stripped_x b3
  subst e2
  rw [std_only a4 b4])
/-- The name of the file as the code has it -/
theorem tdb_wrong2 : ¬TdbLaw (σ := O) userCall (fun io f s => let fn := (s.1.fr f).code.file; print io [pure' (cs "+++"), pure' fn, intS (s.1.fr f).line, pure' (cs "???"), pure' (cs ":"), pure' (cs "x")] none s) userReturn userException := ul_wrong _ (by decide +kernel)
/-- The line with its blanks -/
theorem tdb_wrong3 : ¬TdbLaw (σ := O) userCall (fun io f s => let fn := (canonic (s.1.fr f).code.file s.1).1; print io [pure' (cs "+++"), pure' fn, intS (s.1.fr f).line, pure' (cs "???"), pure' (cs ":"), pure' (getline fn (s.1.fr f).line s.1)] none s) userReturn userException := ul_wrong _ (by decide +kernel)
theorem ue_wrong (p : UE) (a : Str O) (h : (p io0 none a sd).2.1.quitting ≠ (userException io0 none a sd).2.1.quitting) : ¬TdbLaw (σ := O) userCall userLine userReturn p := fun L => h (by
  obtain ⟨r, h1, h2, h3⟩ := (L io0 0 a sd).2.2.2 none; obtain ⟨r', k1, k2, k3⟩ := (tdbLaw_proven io0 0 a sd).2.2.2 none
  cases std_only h1 k1
  match r, h2, h3, k2, k3 with
  | (.error e, s1), h2, _, k2, _ => rw [h2 e s1 rfl, k2 e s1 rfl]
  | (.ok (), s1), _, h3, _, k3 => rw [h3 s1 rfl, k3 s1 rfl])
/-- set_continue also when the write raises -/
theorem tdb_wrong4 : ¬TdbLaw (σ := O) userCall userLine userReturn (fun io c a s => let r := print io [pure' (cs "+++ exception"), a] none s; (r.1, (setContinue c r.2.1, r.2.2))) := ue_wrong _ badS (by decide +kernel)
/-- No set_continue -/
theorem tdb_wrong5 : ¬TdbLaw (σ := O) userCall userLine userReturn (fun io _ a s => print io [pure' (cs "+++ exception"), a] none s) := ue_wrong _ (pure' []) (by decide +kernel)
/-- A return without its value -/
theorem tdb_wrong6 : ¬TdbLaw (σ := O) userCall userLine (fun io _ s => print io [pure' (cs "+++ return"), pure' []] none s) userException := fun L => by
  have := congrArg seen (std_only (L io0 0 (pure' (cs "v")) sd).2.2.1 (tdbLaw_proven io0 0 (pure' (cs "v")) sd).2.2.1); revert this; decide +kernel

/-- Numbers, by the double of each; 30 divided by something is not known -/
def oz : Ops O Int :=
  { str := fun n => pure' (num n), int := fun n => 2 * n
    bin := fun op a b s => match op with
      | .mul => (.ok (a * b / 2), s) | .add => (.ok (a + b), s) | .sub => (.ok (a - b), s) | .floordiv => (.ok (2 * (a / b)), s)
      | .truediv => if a = 60 then (.error ⟨"OverflowError", []⟩, s) else (.ok (2 * a / b), s) | _ => (.ok 0, s) }
def num! (r : Res O Int) : Option Int := match r.1 with | .ok v => some v | .error _ => none
theorem foo_wrong (p : IO O → Ops O Int → Int → S O → Res O Unit) (n : Int) (h : seen (p io0 oz n sd) ≠ seen (foo io0 oz n sd)) : ¬FooLaw p bar := fun L => h (by rw [foo_only (L io0 oz n sd).1 (fooLaw_proven io0 oz n sd).1])
/-- bar gets n -/
theorem foo_wrong1 : ¬FooLaw (σ := O) (V := Int) (fun io o n s => foo io { o with bin := fun op a b s => if op = .mul then (.ok a, s) else o.bin op a b s } n s) bar := foo_wrong _ 2 (by decide +kernel)
/-- An exception of bar is swallowed -/
theorem foo_wrong2 : ¬FooLaw (σ := O) (V := Int) (fun io o n s => (.ok (), (foo io o n s).2)) bar := foo_wrong _ 6 (by decide +kernel)
/-- The answer of bar is not printed -/
theorem foo_wrong3 : ¬FooLaw (σ := O) (V := Int) (fun io o n s => match print io [pure' (cs "foo("), o.str n, pure' (cs ")")] none s with
    | (.error e, s) => (.error e, s) | (.ok (), s) => match o.bin .mul n (o.int 10) s with | (.error e, s) => (.error e, s) | (.ok a, s) => match bar io o a s with | (.error e, s) => (.error e, s) | (.ok _, s) => (.ok (), s)) bar := foo_wrong _ 2 (by decide +kernel)
/-- n*11 -/
theorem foo_wrong4 : ¬FooLaw (σ := O) (V := Int) (fun io o n s => foo io { o with int := fun k => o.int (if k = 10 then 11 else k) } n s) bar := foo_wrong _ 2 (by decide +kernel)
/-- n+10 -/
theorem foo_wrong5 : ¬FooLaw (σ := O) (V := Int) (fun io o n s => foo io { o with bin := fun op => o.bin (if op = .mul then .add else op) } n s) bar := foo_wrong _ 2 (by decide +kernel)
theorem bar_wrong (p : IO O → Ops O Int → Int → S O → Res O Int) (n : Int) (h : num! (p io0 oz n sd) ≠ num! (bar io0 oz n sd)) : ¬FooLaw foo p := fun L => h (by rw [bar_only (L io0 oz n sd).2 (fooLaw_proven io0 oz n sd).2])
/-- bar gives a back -/
theorem bar_wrong1 : ¬FooLaw (σ := O) (V := Int) foo (fun io o a s => bar io { o with bin := fun _ a _ s => (.ok a, s) } a s) := bar_wrong _ 10 (by decide +kernel)
/-- a//2, for an odd number -/
theorem bar_wrong3 : ¬FooLaw (σ := O) (V := Int) foo (fun io o a s => bar io { o with bin := fun op => o.bin (if op = .truediv then .floordiv else op) } a s) := bar_wrong _ 6 (by decide +kernel)
/-- a/3 -/
theorem bar_wrong4 : ¬FooLaw (σ := O) (V := Int) foo (fun io o a s => bar io { o with int := fun _ => o.int 3 } a s) := bar_wrong _ 12 (by decide +kernel)
/-- bar halves without a line -/
theorem bar_wrong2 : ¬FooLaw (σ := O) (V := Int) foo (fun _ o a s => o.bin .truediv a (o.int 2) s) := fun L => by
  have := congrArg seen (bar_only (L io0 oz 10 sd).2 (fooLaw_proven io0 oz 10 sd).2); revert this; decide +kernel

theorem cls_new (w : W) (h1 : w.next = 1) (h2 : w.bynum = [none]) (h3 : w.bplist = []) : Cls w := by
  refine ⟨by rw [h1, h2]; rfl, by rw [h2]; rfl, fun k i h => ?_, by rw [h3]; exact .nil, fun k => ?_⟩
  · rw [h2] at h; cases k <;> cases h
  · have : atKey w k = [] := by unfold atKey live; rw [h2]; rfl
    rw [if_pos this, h3]; rfl
theorem we_ok : Cls ({} : W) ∧ Older ({} : W) := ⟨cls_new _ rfl rfl rfl, fun f g h => by simp at h⟩
/-- Another program -/
theorem test_wrong1 : ¬TestLaw (σ := O) (fun io c w => test io (fun _ => c (cs "bdb.foo(10)")) w) := fun L => by
  obtain ⟨b, w1, _, _, h, _⟩ := L io0 (fun t _ => if t = cs "import bdb; bdb.foo(10)" then .bad ⟨"A", []⟩ else .bad ⟨"B", []⟩) {} we_ok.1 we_ok.2
  exact absurd (show clsOf (test io0 (fun _ _ => .bad ⟨"B", []⟩) ({} : W)) = "A" from congrArg clsOf (h _ (if_pos rfl))) (by decide +kernel)
/-- The program runs without a trace function -/
theorem test_wrong2 : ¬TestLaw (σ := O) (fun io c w => match c (cs "import bdb; bdb.foo(10)") (tdb io) with | .bad _ => test io c w | .code q => match q 0 0 w with | (.ok _, w) => (.ok (), w) | (.error e, w) => (.error e, w)) := fun L => by
  obtain ⟨b, w1, _, _, _, h⟩ := L io0 (fun _ _ => .code fun _ _ w => (if w.on = none then .ok 0 else .error ⟨"A", []⟩, w)) {} we_ok.1 we_ok.2
  have h := (h _ rfl).2 (by decide)
  exact absurd (show "" = "A" from congrArg clsOf h) (by decide)
/-- t = Bdb(), which prints nothing -/
theorem test_wrong3 : ¬TestLaw (σ := O) (fun io c w => test io (fun t _ => c t plain) w) := fun L => by
  obtain ⟨b, w1, _, _, h, _⟩ := L io0 (fun _ u => if (seen (u.line 0 sd)).2 = [] then .bad ⟨"B", []⟩ else .bad ⟨"A", []⟩) {} we_ok.1 we_ok.2
  have k : ¬(seen (userLine io0 0 sd)).2 = [] := by decide +kernel
  have h := h ⟨"A", []⟩ (by dsimp only; rw [if_neg k])
  exact absurd (show clsOf (test io0 (fun _ _ => .bad ⟨"B", []⟩) ({} : W)) = "A" from congrArg clsOf h) (by decide +kernel)
/-- Its user_return is that of Bdb -/
theorem test_wrong4 : ¬TestLaw (σ := O) (fun io c w => test io (fun t u => c t { u with ret := plain.ret }) w) := fun L => by
  obtain ⟨b, w1, _, _, h, _⟩ := L io0 (fun _ u => if (seen (u.ret (pure' []) sd)).2 = [] then .bad ⟨"B", []⟩ else .bad ⟨"A", []⟩) {} we_ok.1 we_ok.2
  have k : ¬(seen (userReturn io0 (pure' []) sd)).2 = [] := by decide +kernel
  have h := h ⟨"A", []⟩ (by dsimp only; rw [if_neg k])
  exact absurd (show clsOf (test io0 (fun _ _ => .bad ⟨"B", []⟩) ({} : W)) = "A" from congrArg clsOf h) (by decide +kernel)
/-- Skip patterns or the state of another Bdb are kept: set_trace on the old one -/
theorem mod_wrong1 : ¬ModLaw (fun s w => (.ok (), setTrace (some s) none w)) := fun L => by
  have C : Cls ({ skip := [cs "a"] } : W) := cls_new _ rfl rfl rfl
  obtain ⟨b, F, sv, r, h, _⟩ := L 0 { skip := [cs "a"] } C fun f g h => by simp at h
  exact absurd (show (setTrace (some 0) none { skip := [cs "a"] }).skip = [] from congrArg (fun r => r.2.skip) h) (by decide +kernel)
/-- From the caller, as the docstring says, and not from the frame of set_trace itself -/
theorem mod_wrong2 : ¬ModLaw (fun s w => bnd (mkBdb none (cs "settrace") w) fun _ w => (.ok (), setTrace (w.fr s).back none w)) := fun L => by
  let w : W := { fr := fun x => { line := 0, code := ⟨[], [], 0, false, []⟩, back := if x = 1 then some 0 else none } }
  have C : Cls w := cls_new _ rfl rfl rfl
  obtain ⟨b, F, sv, r, h, _, _, _, k⟩ := L 1 w C fun f g h => by simp only [w] at h; split at h <;> cases h; omega
  have h1 := (k 1).1 (.here 1)
  have h2 := congrArg (fun r => (r.2.fr 1).trace) h
  have h3 : (F 1).trace = true := by rw [h1.1]
  exact absurd (h2.trans h3) (by decide +kernel)
/-- The trace function is not on -/
theorem mod_wrong3 : ¬ModLaw (fun s w => match modSetTrace s w with | (r, w) => (r, { w with on := none })) := fun L => by
  obtain ⟨b, F, sv, r, h, _⟩ := L 0 {} we_ok.1 we_ok.2
  exact nomatch (show none = some Meth.dispatch from congrArg (fun r => r.2.on) h)

/-! ### The entries -/
def PrintHere : Prop := ∀ σ : Type, BpprintLaw (bpprint (σ := σ))
theorem printHere : PrintHere := fun _ => bpprintLaw_proven
def DemoHere : Prop := (∀ σ : Type, TdbLaw (σ := σ) userCall userLine userReturn userException) ∧ (∀ σ V : Type, FooLaw (σ := σ) (V := V) foo bar) ∧ (∀ σ : Type, TestLaw (σ := σ) test) ∧ ModLaw modSetTrace
theorem demoHere : DemoHere := ⟨fun _ => tdbLaw_proven, fun _ _ => fooLaw_proven, fun _ => testLaw_proven, modLaw_proven⟩
end PyLean.TextLibs.Bd.Demo
