import PyLean.CoreLibs.Rsc.Wrong
import PyLean.CoreLibs.Rin.Proofs

/-! A small world for the laws of Rin, that of Rsc with a terminal: two statements that run in the loop, and functions that the laws refute. Objects are numbers as in Rsc/Wrong.lean; 2 is "<stdin>", 16 the file, 11 and 12 are trees with the sources 5 and 4, 50 to 53 are an exception, a SyntaxError, a MemoryError and a SystemExit, 60 is None, 7 and 8 are the lines of a source. -/

namespace PyLean.CoreLibs.Rin
open Rsc

inductive New | tty (fp n : Nat) | setsys (k : Str) (v : Option Nat) | enc (o : Nat) | str (o : Nat) | parse (fp n : Nat) (e : Option (List Nat)) (p1 p2 : List Nat) (fl : Bool) (a : Nat) | lines (o : Nat) | lineno (e : Exc Nat) | asint (o : Nat) | settext (e : Exc Nat) (l : Nat)
  deriving DecidableEq
abbrev L := List (Say ⊕ New)
def tell (x : New) (s : St Nat L) : St Nat L := { s with out := s.out ++ [.inr x] }
def lift {A : Type} (f : St Nat Rsc.Log → A × St Nat Rsc.Log) (s : St Nat L) : A × St Nat L :=
  let r := f { s with out := [] }; (r.1, { r.2 with out := s.out ++ r.2.out.map .inl })
def reads (s : St Nat L) : Nat := (s.out.filter fun x => match x with | .inr (.parse ..) => true | _ => false).length
/-- prog: what the parser gives, and E_EOF behind it; bad: the calls that fail, with the exception e; gone: what is not in sys; n: lineno as an int; tty: whether the file is a terminal -/
def V (prog : List (Parsed Nat)) (e : Nat := 50) (bad : Ptr Nat → Bool := fun _ => false) (gone : Str → Bool := fun _ => false) (n : Int := 1) (inspect : Int := 0) (std tty : Bool := true) (over : Bool := false) : World Nat L where
  ptr c s := let r := lift ((Rsc.W0 bad).ptr c) s; (r.1, if r.1 = none then { r.2 with exc := some (.obj e) } else r.2)
  num c := lift (Rsc.W0.num c)
  look c s := match c with | .sys k => if gone k then (.missing, s) else lift (Rsc.W0.look c) s | _ => lift (Rsc.W0.look c) s
  utf8 o s := (some [o, 0, 1], (lift (Rsc.W0.utf8 o) s).2)
  buffer o := lift (Rsc.W0.buffer o)
  read2 o := lift (Rsc.W0.read2 o)
  eff x l := l ++ [.inl (.did x)]
  print s := (!over, { (lift Rsc.W0.print s).2 with exc := none })
  kind := Rsc.W0.kind
  bytesOf o _ := Rsc.W0.bytesOf o []
  textOf := Rsc.W0.textOf
  isDict := Rsc.W0.isDict
  isCode := Rsc.W0.isCode
  callable _ _ := true
  coFlags := Rsc.W0.coFlags
  dictOf := Rsc.W0.dictOf
  builtins _ := 21
  anon := Rsc.W0.anon
  magic := Rsc.W0.magic
  interactive p m s := (tty, tell (.tty p m) s)
  setSys k v s := (0, tell (.setsys k v) s)
  encodingOf o s := (.found 3, tell (.enc o) s)
  strOf o s := (if bad (.fromC o) then (none, tell (.str o) { s with exc := some (.obj e) }) else (some 1, tell (.str o) s))
  parse p m c p1 p2 f a s := ((prog[reads s]?).getD (.null 11), tell (.parse p m c p1 p2 f a) s)
  splitlines o s := (some [7, 8], tell (.lines o) s)
  linenoOf x s := (some 19, tell (.lineno x) s)
  asInt o s := (n, tell (.asint o) s)
  setText x l s := tell (.settext x l) s
  isStdin _ := std
  isNone o := o = 60
  pyNone := 60
  isSyntaxError o := o = 51
  isMemoryError o := o = 52
  isSystemExit o := o = 53
  inspect _ := inspect
  typeName _ := u "int"
def st (e : Option (Exc Nat) := none) (f : Nat := 0) : St Nat L := ⟨e, f, 0, []⟩
def isEval : Ptr Nat → Bool | .eval .. => true | _ => false
def isArena : Ptr Nat → Bool | .newArena => true | _ => false
def isStr : Ptr Nat → Bool | .fromC _ => true | _ => false
def isDecode : Ptr Nat → Bool | .decode _ => true | _ => false
def one' : List (Parsed Nat) := [.tree 11 5]

/-! The loop with at most n rounds, which the kernel can run -/
section
variable {O S : Type} (W : World O S)
def roundsN (fp name : O) : Nat → Nat → St O S → Option (Res (Option O) × St O S)
  | 0, _, _ => none
  | n + 1, k, s => match one_ W fp name true s with
    | (.ends, s) => some (.ends, s)
    | (.crash, s) => some (.crash, s)
    | (.gives m, s) => match (if m = -1 then s.exc else none) with
      | some e =>
        let mem := is (fun _ => false) W.isMemoryError e
        if mem ∧ k + 1 > 16 then some (.gives none, s)
        else if W.inspect s.out = 0 ∧ is (fun _ => false) W.isSystemExit e then some (.gives none, s)
        else match W.print s with
          | (true, s) => roundsN fp name n (if mem then k + 1 else 0) s
          | (false, s) => some (.ends, s)
      | none => if m = eof then some (.gives (some W.pyNone), s) else roundsN fp name n 0 s
variable {W}
theorem roundsN_le {p m : O} : ∀ n k (s : St O S) r, roundsN W p m n k s = some r → rounds_ W p m k s = some r
  | 0, _, _, _, h => by simp [roundsN] at h
  | n + 1, k, s, r, h => by
    rw [rounds_]; unfold roundsN at h; revert h; generalize one_ W p m true s = c; rcases c with ⟨x | _ | _, t⟩
    · dsimp only; generalize (if x = -1 then t.exc else none) = c; rcases c with _ | e <;> dsimp only
      · split
        · exact id
        · exact roundsN_le n _ _ _
      · split
        · exact id
        · split
          · exact id
          · generalize W.print t = c; rcases c with ⟨_ | _, t⟩
            · exact id
            · exact roundsN_le n _ _ _
    · exact id
    · exact id
theorem loopBy_le {R R' : Nat → St O S → Option (Res (Option O) × St O S)} (q : ∀ k s r, R k s = some r → R' k s = some r) {fl} {s : St O S} {r} : loopBy W R fl s = some r → loopBy W R' fl s = some r := by
  have h : ∀ (s : St O S) r, (if fl then R 0 s else (R 0 { s with flags := 0 }).map fun r => (r.1, { r.2 with flags := s.flags })) = some r →
      (if fl then R' 0 s else (R' 0 { s with flags := 0 }).map fun r => (r.1, { r.2 with flags := s.flags })) = some r := fun s r h => by
    cases fl
    · simp only [Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h ⊢; obtain ⟨a, b, c⟩ := h; exact ⟨a, q _ _ _ b, c⟩
    · simp only [ite_true] at h ⊢; exact q _ _ _ h
  have g : ∀ {n d : Str} {f g g' : St O S → Option (Res (Option O) × St O S)} {r}, (∀ s, g s = some r → g' s = some r) → ∀ s, withPrompt_ W n d f g s = some r → withPrompt_ W n d f g' s = some r := by
    intro n d f g g' r h s; unfold withPrompt_ found ask below; dsimp only
    rcases W.look (.sys n) s with ⟨_ | _ | a, s⟩ <;> simp only
    · exact id
    · rcases W.ptr (.lit d) s with ⟨_ | v, s⟩ <;> simp only <;> split <;> exact h _
    · exact h _
  unfold loopBy; exact g (g fun s => h s r) s
end
/-- At most thirty rounds -/
def loopN (W : World Nat L) (p n : Nat) (fl : Bool) (s : St Nat L) := loopBy W (roundsN W p n 30) fl s
theorem loopN_eq {W : World Nat L} {p n : Nat} {fl} {s : St Nat L} {r} (h : loopN W p n fl s = some r) : loop_ W p n fl s = some r := loopBy_le (fun k s r => roundsN_le 30 k s r) h
def toldN (W : World Nat L) (r : Option (Res (Option Nat) × St Nat L)) := told_ W r
/-- Two loops that end in other ways are not the same -/
theorem differ {A : Type} [DecidableEq A] {W W' : World Nat L} {p n p' n' fl fl' s s'} {f g : Res (Option Nat) × St Nat L → A}
    (h : (match loopN W p n fl s, loopN W' p' n' fl' s' with | some a, some b => decide (f a ≠ g b) | _, _ => false) = true) : (loop_ W p n fl s).map f ≠ (loop_ W' p' n' fl' s').map g := by
  rcases h1 : loopN W p n fl s with _ | a <;> rcases h2 : loopN W' p' n' fl' s' with _ | b <;> rw [h1, h2] at h <;> simp at h
  rw [loopN_eq h1, loopN_eq h2]; simpa using h
theorem differ' {W W' : World Nat L} {p n p' n' fl fl' s s'} (h : (match loopN W p n fl s, loopN W' p' n' fl' s' with | some a, some b => decide (a ≠ b) | _, _ => false) = true) : loop_ W p n fl s ≠ loop_ W' p' n' fl' s' := by
  have := differ (f := id) (g := id) h; simpa using this
theorem ended {W : World Nat L} {p n fl s x} (h : (match loopN W p n fl s with | some a => decide (x ≠ some a) | none => false) = true) : x ≠ loop_ W p n fl s := by
  rcases h1 : loopN W p n fl s with _ | a <;> rw [h1] at h <;> simp at h
  rw [loopN_eq h1]; exact h

/-- Two statements run in the loop, and the second one raises. The prompts are set first; each statement is read with the encoding of stdin and the two prompts, runs in `__main__` with the name "<stdin-N>", and registers its source; the streams are flushed after the first, and the exception of the second is printed. -/
theorem terminal : (loopN (V [.tree 11 5, .tree 12 4] (gone := (· = u "ps1"))) 16 2 true (st)).map (fun r => (r.1, r.2.count, r.2.out.take 22)) = some (.gives (some 60), 2,
    [.inl (.ptr (.lit (u ">>> "))), .inr (.setsys (u "ps1") (some 19)), .inl (.look (.sys (u "ps2"))), .inl (.ptr .newArena), .inl (.look (.sys (u "stdin"))), .inr (.enc 19), .inl (.utf8 3), .inl (.look (.sys (u "ps2"))), .inr (.str 19), .inl (.utf8 1), .inr (.parse 16 2 (some [3]) [] [1] true 10),
      .inl (.ptr .main), .inl (.ptr (.sub 2 1 6)), .inl (.ptr (.format (u "<") 19 (u "-0>"))), .inl (.look (.item 15 (u "__name__"))), .inl (.ptr (.compile 11 19 true (-1) 10 (some 20))), .inl (.ptr (.import_ (u "linecache") (u "_register_code"))), .inl (.ptr (.register 18 12 5 2)), .inl (.num (.audit 12)), .inl (.num (.contains 15 (u "__builtins__"))), .inl (.num (.setItem 15 (u "__builtins__") 21)), .inl (.ptr (.eval 12 15 (some 15)))]) := by
  decide +kernel

/-! ### pyrun_one_parse_ast(): the encoding of sys.stdin for each file; the prompts the other way round; an exception of str() stays; the end of the file is -1; its exception stays -/
theorem parseOne_wrong1 : ¬Law { fns with parseOne := fun W p n fl a s => parseOne_ { W with isStdin := fun _ => true } p n fl a s } := fun q => absurd (parseOne_det q (V one' (std := false)) 16 2 true 10 (st)) (by decide +kernel)
theorem parseOne_wrong2 : ¬Law { fns with parseOne := fun W p n fl a s => parseOne_ { W with parse := fun p n e p1 p2 => W.parse p n e p2 p1 } p n fl a s } := fun q => absurd (parseOne_det q (V one' (gone := (· = u "ps1"))) 16 2 true 10 (st)) (by decide +kernel)
theorem parseOne_wrong3 : ¬Law { fns with parseOne := fun W p n fl a s => let r := parseOne_ W p n fl a s; (r.1, if r.2.exc = none then { r.2 with exc := (ask (W.strOf n s) (fun s => s.exc) fun _ s => s.exc) } else r.2) } := fun q => absurd (parseOne_det q (V one' (bad := isStr)) 16 2 true 10 (st)) (by decide +kernel)
theorem parseOne_wrong4 : ¬Law { fns with parseOne := fun W p n fl a s => let r := parseOne_ W p n fl a s; ((if r.1.1 = 11 then -1 else r.1.1, r.1.2), r.2) } := fun q => absurd (parseOne_det q (V []) 16 2 true 10 (st)) (by decide +kernel)
theorem parseOne_wrong5 : ¬Law { fns with parseOne := fun W p n fl a s => let r := parseOne_ W p n fl a s; (r.1, if r.1.1 = 11 then { r.2 with exc := s.exc } else r.2) } := fun q => absurd (parseOne_det q (V []) 16 2 true 10 (st (some (.obj 50)))) (by decide +kernel)
/-! ### _PyRun_InteractiveOne(): the arena is not freed; text is not set; each exception gets one; the line behind it; the source is not registered; the streams are not flushed; a name that is no str; 0 for an exception -/
def muteR {O S : Type} (W : World O S) (p : Eff O → Bool) : World O S := { W with eff := fun e s => if p e then s else W.eff e s }
theorem one_wrong1 : ¬Law { fns with one := fun W p n fl s => one_ (muteR W isFree) p n fl s } := fun q => absurd (one_det q (V one') 16 2 true (st)) (by decide +kernel)
theorem one_wrong2 : ¬Law { fns with one := fun W p n fl s => one_ { W with isSyntaxError := fun _ => false } p n fl s } := fun q => absurd (one_det q (V one' 51 isEval) 16 2 true (st)) (by decide +kernel)
theorem one_wrong3 : ¬Law { fns with one := fun W p n fl s => one_ { W with isSyntaxError := fun _ => true } p n fl s } := fun q => absurd (one_det q (V one' 50 isEval) 16 2 true (st)) (by decide +kernel)
theorem one_wrong4 : ¬Law { fns with one := fun W p n fl s => one_ { W with asInt := fun o s => ((W.asInt o s).1 + 1, (W.asInt o s).2) } p n fl s } := fun q => absurd (one_det q (V one' 51 isEval) 16 2 true (st)) (by decide +kernel)
theorem one_wrong5 : ¬Law { fns with one := fun W p n fl s => one_ { W with ptr := fun c s => match c with | .register .. => (some n, s) | _ => W.ptr c s } p n fl s } := fun q => absurd (one_det q (V one') 16 2 true (st)) (by decide +kernel)
theorem one_wrong6 : ¬Law { fns with one := fun W p n fl s => one_ { W with num := fun c s => match c with | .flush _ => (0, s) | _ => W.num c s } p n fl s } := fun q => absurd (one_det q (V one') 16 2 true (st)) (by decide +kernel)
theorem one_wrong7 : ¬Law { fns with one := fun W p n fl s => one_ { W with kind := fun o => if W.kind o = .other then .str else W.kind o } p n fl s } := fun q => absurd (one_det q (V one') 16 40 true (st)) (by decide +kernel)
theorem one_wrong8 : ¬Law { fns with one := fun W p n fl s => let r := one_ W p n fl s; (if r.1 = .gives (-1) then .gives 0 else r.1, r.2) } := fun q => absurd (one_det q (V one' 50 isEval) 16 2 true (st)) (by decide +kernel)
/-! ### PyRun_InteractiveOneObject() and PyRun_InteractiveOneFlags(): an exception is not printed; no flush behind it; the end of the file is 0; for the second one also: the name is not decoded; a name that fails is not printed; the flags are lost -/
theorem oneObject_wrong1 : ¬Law { fns with oneObject := fun W p n fl s => one_ W p n fl s } := fun q => absurd (oneObject_det q (V one' 50 isEval) 16 2 true (st)) (by decide +kernel)
theorem oneObject_wrong2 : ¬Law { fns with oneObject := fun W p n fl s => andThen (one_ W p n fl s) fun n s => if n = -1 then printed W (-1) s else (.gives n, s) } := fun q => absurd (oneObject_det q (V one' 50 isEval) 16 2 true (st)) (by decide +kernel)
theorem oneObject_wrong3 : ¬Law { fns with oneObject := fun W p n fl s => let r := oneObject_ W p n fl s; (if r.1 = .gives 11 then .gives 0 else r.1, r.2) } := fun q => absurd (oneObject_det q (V []) 16 2 true (st)) (by decide +kernel)
theorem oneFlags_wrong1 : ¬Law { fns with oneFlags := fun W p n fl s => oneObject_ W p n fl s } := fun q => absurd (oneFlags_det q (V one') 16 5 true (st)) (by decide +kernel)
theorem oneFlags_wrong2 : ¬Law { fns with oneFlags := fun W p c fl s => ask (W.ptr (.decode c) s) (fun s => (.gives (-1), s)) fun n s => oneObject_ W p n fl s } := fun q => absurd (oneFlags_det q (V one' 50 isDecode) 16 5 true (st)) (by decide +kernel)
theorem oneFlags_wrong3 : ¬Law { fns with oneFlags := fun W p c _ s => oneFlags_ W p c false s } := fun q => absurd (oneFlags_det q (V one') 16 5 true (st)) (by decide +kernel)
/-! ### _PyRun_InteractiveLoop(): it goes on after SystemExit; each exception ends it; a prompt is not set; the flags of the caller are those of a loop without flags; they get what the loop has; it begins with one MemoryError, so sixteen end it; nothing is printed -/
theorem loop_wrong1 : ¬Law { fns with loop := fun W p n fl s => loop_ { W with isSystemExit := fun _ => false } p n fl s } := fun q => by have h := loop_det q (V one' 53 isEval) 16 2 true (st); dsimp only at h; exact differ' (by decide +kernel) h
theorem loop_wrong2 : ¬Law { fns with loop := fun W p n fl s => loop_ { W with isSystemExit := fun _ => true } p n fl s } := fun q => by have h := loop_det q (V one' 50 isEval) 16 2 true (st); dsimp only at h; exact differ' (by decide +kernel) h
theorem loop_wrong3 : ¬Law { fns with loop := fun W p n fl s => loop_ { W with setSys := fun _ _ s => (0, s) } p n fl s } := fun q => by have h := loop_det q (V one' (gone := (· = u "ps2"))) 16 2 true (st); dsimp only at h; exact differ' (by decide +kernel) h
theorem loop_wrong4 : ¬Law { fns with loop := fun W p n _ s => loop_ W p n true s } := fun q => by have h := loop_det q { V one' with parse := fun p n c a b f x s => ((V one').parse p n c a b f x { s with flags := s.flags + 1 }) } 16 2 false (st none 7); dsimp only at h; exact differ' (by decide +kernel) h
theorem loop_wrong5 : ¬Law { fns with loop := fun W p n fl s => (loop_ W p n true { s with flags := if fl then s.flags else 0 }) } := fun q => by have h := loop_det q (V one') 16 2 false (st none 7); dsimp only at h; exact differ' (by decide +kernel) h
theorem loop_wrong6 : ¬Law { fns with loop := fun W p n fl s => loopBy W (fun k s => rounds_ W p n (k + 1) s) fl s } := fun q => by
  have h := loop_det q (V (List.replicate 16 (.tree 11 5)) 52 isArena) 16 2 true (st)
  have h1 : loopN (V (List.replicate 16 (.tree 11 5)) 52 isArena) 16 2 true (st) ≠ loopBy (V (List.replicate 16 (.tree 11 5)) 52 isArena) (fun k s => roundsN (V (List.replicate 16 (.tree 11 5)) 52 isArena) 16 2 30 (k + 1) s) true (st) := by decide +kernel
  rcases h2 : loopN (V (List.replicate 16 (.tree 11 5)) 52 isArena) 16 2 true (st) with _ | a
  · exact absurd h2 (by decide +kernel)
  rcases h3 : loopBy (V (List.replicate 16 (.tree 11 5)) 52 isArena) (fun k s => roundsN (V (List.replicate 16 (.tree 11 5)) 52 isArena) 16 2 30 (k + 1) s) true (st) with _ | b
  · exact absurd h3 (by decide +kernel)
  rw [loopN_eq h2] at h; have := loopBy_le (fun k s r => roundsN_le 30 (k + 1) s r) h3
  exact h1 (by rw [h2, h3]; rw [← h, ← this])
theorem loop_wrong7 : ¬Law { fns with loop := fun W p n fl s => loop_ { W with print := fun s => (true, { s with exc := none }) } p n fl s } := fun q => by have h := loop_det q (V one' 50 isEval) 16 2 true (st); dsimp only at h; exact differ' (by decide +kernel) h
/-! ### PyRun_InteractiveLoopFlags(): the flags are lost; a failure is 0; a name that fails is not printed -/
def zero {O S : Type} (r : Res Int × St O S) : Res Int × St O S := (if r.1 = .gives (-1) then .gives 0 else r.1, r.2)
theorem decoded {s : St Nat L} {W : World Nat L} {p c n : Nat} {fl} {s'} (h : W.ptr (.decode c) s = (some n, s')) : loopFlags_ W p c fl s = told_ W (loop_ W p n fl s') := by unfold loopFlags_ ask; rw [h]
theorem loopFlags_wrong1 : ¬Law { fns with loopFlags := fun W p c _ s => loopFlags_ W p c false s } := fun q => by have h := loopFlags_det q { V one' 53 isEval with parse := fun p n c a b f x s => ((V one').parse p n c a b f x { s with flags := s.flags + 1 }) } 16 5 true (st none 7); dsimp only at h; rw [decoded rfl, decoded rfl] at h; unfold told_ at h; exact differ (by decide +kernel) h
theorem loopFlags_wrong2 : ¬Law { fns with loopFlags := fun W p c fl s => (loopFlags_ W p c fl s).map zero } := fun q => by have h := loopFlags_det q (V one' (e := 53) (bad := isEval)) 16 5 true (st); dsimp only at h; rw [decoded rfl] at h; unfold told_ at h; rw [Option.map_map] at h; exact differ (by decide +kernel) h
theorem loopFlags_wrong3 : ¬Law { fns with loopFlags := fun W p c fl s => ask (W.ptr (.decode c) s) (fun s => some (.gives (-1), s)) fun n s => told_ W (loop_ W p n fl s) } := fun q => absurd (loopFlags_det q (V one' 50 isDecode) 16 5 true (st)) (by show some _ ≠ some _; decide +kernel)
/-! ### _PyRun_AnyFile(): a terminal stays open; it is closed though closeit is 0; no name is "<stdin>"; no file is a terminal; each one is -/
theorem named {W : World Nat L} {p n : Nat} {c fl s s'} (h : W.interactive p n s = (true, s')) : any_ W p (some n) c fl s = (loop_ W p n fl s').map fun r => andThen r fun o s => (.gives o, if c = 0 then s else does W.toWorld (.fclose p) s) := by unfold any_; dsimp only; rw [h]
theorem any_wrong1 : ¬Law { fns with any := fun W p n _ fl s => any_ W p n 0 fl s } := fun q => by have h := any_det q (V one') 16 (some 2) 1 true (st); dsimp only at h; rw [named rfl, named rfl] at h; exact differ (by decide +kernel) h
theorem any_wrong2 : ¬Law { fns with any := fun W p n _ fl s => any_ W p n 1 fl s } := fun q => by have h := any_det q (V one') 16 (some 2) 0 true (st); dsimp only at h; rw [named rfl, named rfl] at h; exact differ (by decide +kernel) h
theorem any_wrong3 : ¬Law { fns with any := fun W p n c fl s => any_ { W with ptr := fun x s => match x with | .lit _ => W.ptr (.lit (u "<stdin>")) s | _ => W.ptr x s } p n c fl s } := fun q => absurd (any_det q (V one' (bad := fun _ => true)) 16 none 1 true (st)) (by show some _ ≠ some _; decide +kernel)
theorem any_wrong4 : ¬Law { fns with any := fun W p n c fl s => any_ { W with interactive := fun p n s => (false, (W.interactive p n s).2) } p n c fl s } := fun q => by
  have h := any_det q (V one') 16 (some 2) 1 true (st)
  rw [named rfl] at h
  have h1 : (loop_ (V one') 16 2 true ((V one').interactive 16 2 (st)).2).map (fun r => andThen r fun o s => (.gives o, if (1 : Int) = 0 then s else does (V one').toWorld (.fclose 16) s)) ≠ some (let r := simpleFile_ (V one').toWorld 16 2 1 true ((V one').interactive 16 2 (st)).2; (.gives r.1, r.2)) := by
    rcases h2 : loopN (V one') 16 2 true ((V one').interactive 16 2 (st)).2 with _ | a
    · exact absurd h2 (by decide +kernel)
    · rw [loopN_eq h2, Option.map_some]
      have h3 : (loopN (V one') 16 2 true ((V one').interactive 16 2 (st)).2).map (fun r => andThen r fun o s => (.gives o, if (1 : Int) = 0 then s else does (V one').toWorld (.fclose 16) s)) ≠ some (let r := simpleFile_ (V one').toWorld 16 2 1 true ((V one').interactive 16 2 (st)).2; (.gives r.1, r.2)) := by decide +kernel
      rw [h2] at h3; exact h3
  exact h1 h.symm
theorem any_wrong5 : ¬Law { fns with any := fun W p n c fl s => match n with | none => any_ W p none c fl s | some n => some (let r := simpleFile_ W.toWorld p n 0 fl (W.interactive p n s).2; (.gives r.1, r.2)) } := fun q => absurd (any_det q (V one' (tty := false)) 16 (some 2) 1 true (st)) (by show some _ ≠ some _; decide +kernel)
/-! ### PyRun_AnyFileExFlags(): a name that fails is not printed; closeit is lost; the flags are lost; NULL as a name is decoded; always 0 -/
theorem anyEx_file {W : World Nat L} {p c n : Nat} {x fl s s' s''} (h : W.ptr (.decode c) s = (some n, s')) (h1 : W.interactive p n s' = (false, s'')) : anyEx_ W p (some c) x fl s = told_ W (some (let r := simpleFile_ W.toWorld p n x fl s''; (.gives r.1, r.2))) := by unfold anyEx_ any_ ask; dsimp only; rw [h]; dsimp only; rw [h1]
theorem anyEx_wrong1 : ¬Law { fns with anyEx := fun W p c x fl s => match c with | none => anyEx_ W p none x fl s | some c => ask (W.ptr (.decode c) s) (fun s => some (.gives (-1), s)) fun n s => told_ W (any_ W p (some n) x fl s) } := fun q => absurd (anyEx_det q (V one' 50 isDecode) 16 (some 5) 1 true (st)) (by show some _ ≠ some _; decide +kernel)
theorem anyEx_wrong2 : ¬Law { fns with anyEx := fun W p c _ fl s => anyEx_ W p c 0 fl s } := fun q => by have h := anyEx_det q (V one' (tty := false)) 16 (some 5) 1 true (st); dsimp only at h; rw [anyEx_file rfl rfl, anyEx_file rfl rfl] at h; exact absurd h (by show some _ ≠ some _; decide +kernel)
theorem anyEx_wrong3 : ¬Law { fns with anyEx := fun W p c x _ s => anyEx_ W p c x false s } := fun q => by have h := anyEx_det q (V one' (tty := false)) 16 (some 5) 1 true (st); dsimp only at h; rw [anyEx_file rfl rfl, anyEx_file rfl rfl] at h; exact absurd h (by show some _ ≠ some _; decide +kernel)
theorem anyEx_wrong4 : ¬Law { fns with anyEx := fun W p c x fl s => (anyEx_ W p c x fl s).map zero } := fun q => absurd (anyEx_det q (V one' 50 isDecode) 16 (some 5) 1 true (st)) (by show some _ ≠ some _; decide +kernel)
/-! ### PyRun_AnyFile(), PyRun_AnyFileEx(), PyRun_AnyFileFlags(): the file is closed, or never; the flags are there, or lost; the name is lost -/
theorem anyFile_wrong1 : ¬Law { fns with anyFile := fun W p c s => anyEx_ W p c 1 false s } := fun q => by have h := anyFile_det q (V one' (tty := false)) 16 (some 5) (st); dsimp only at h; unfold anyFile_ at h; rw [anyEx_file rfl rfl, anyEx_file rfl rfl] at h; exact absurd h (by show some _ ≠ some _; decide +kernel)
theorem anyFile_wrong2 : ¬Law { fns with anyFile := fun W p c s => anyEx_ W p c 0 true s } := fun q => by have h := anyFile_det q (V one' (tty := false)) 16 (some 5) (st); dsimp only at h; unfold anyFile_ at h; rw [anyEx_file rfl rfl, anyEx_file rfl rfl] at h; exact absurd h (by show some _ ≠ some _; decide +kernel)
theorem anyFile_wrong3 : ¬Law { fns with anyFile := fun W p c s => (anyEx_ W p c 0 false s).map zero } := fun q => absurd (anyFile_det q (V one' 50 isDecode) 16 (some 5) (st)) (by show some _ ≠ some _; decide +kernel)
theorem anyClose_wrong1 : ¬Law { fns with anyClose := fun W p c _ s => anyEx_ W p c 0 false s } := fun q => by have h := anyClose_det q (V one' (tty := false)) 16 (some 5) 1 (st); dsimp only at h; unfold anyClose_ at h; rw [anyEx_file rfl rfl, anyEx_file rfl rfl] at h; exact absurd h (by show some _ ≠ some _; decide +kernel)
theorem anyClose_wrong2 : ¬Law { fns with anyClose := fun W p c x s => anyEx_ W p c x true s } := fun q => by have h := anyClose_det q (V one' (tty := false)) 16 (some 5) 1 (st); dsimp only at h; unfold anyClose_ at h; rw [anyEx_file rfl rfl, anyEx_file rfl rfl] at h; exact absurd h (by show some _ ≠ some _; decide +kernel)
theorem anyClose_wrong3 : ¬Law { fns with anyClose := fun W p c x s => (anyEx_ W p c x false s).map zero } := fun q => absurd (anyClose_det q (V one' 50 isDecode) 16 (some 5) 1 (st)) (by show some _ ≠ some _; decide +kernel)
theorem anyFlags_wrong1 : ¬Law { fns with anyFlags := fun W p c fl s => anyEx_ W p c 1 fl s } := fun q => by have h := anyFlags_det q (V one' (tty := false)) 16 (some 5) true (st); dsimp only at h; unfold anyFlags_ at h; rw [anyEx_file rfl rfl, anyEx_file rfl rfl] at h; exact absurd h (by show some _ ≠ some _; decide +kernel)
theorem anyFlags_wrong2 : ¬Law { fns with anyFlags := fun W p c _ s => anyEx_ W p c 0 false s } := fun q => by have h := anyFlags_det q (V one' (tty := false)) 16 (some 5) true (st); dsimp only at h; unfold anyFlags_ at h; rw [anyEx_file rfl rfl, anyEx_file rfl rfl] at h; exact absurd h (by show some _ ≠ some _; decide +kernel)
theorem anyFlags_wrong3 : ¬Law { fns with anyFlags := fun W p c fl s => (anyEx_ W p c 0 fl s).map zero } := fun q => absurd (anyFlags_det q (V one' 50 isDecode) 16 (some 5) true (st)) (by show some _ ≠ some _; decide +kernel)
/-! ### PyRun_InteractiveOne(), PyRun_InteractiveLoop(): the flags are there; the name is not decoded; always 0 -/
theorem oneShort_wrong1 : ¬Law { fns with oneShort := fun W p c s => oneFlags_ W p c true s } := fun q => absurd (oneShort_det q (V one') 16 5 (st)) (by decide +kernel)
theorem oneShort_wrong2 : ¬Law { fns with oneShort := fun W p c s => oneObject_ W p c false s } := fun q => absurd (oneShort_det q (V one') 16 5 (st)) (by decide +kernel)
theorem oneShort_wrong3 : ¬Law { fns with oneShort := fun W p c s => zero (oneFlags_ W p c false s) } := fun q => absurd (oneShort_det q (V one' 50 isDecode) 16 5 (st)) (by decide +kernel)
theorem loopShort_wrong1 : ¬Law { fns with loopShort := fun W p c s => loopFlags_ W p c true s } := fun q => by have h := loopShort_det q { V one' with parse := fun p n c a b f x s => ((V one').parse p n c a b f x { s with flags := s.flags + 1 }) } 16 5 (st none 7); dsimp only at h; unfold loopShort_ at h; rw [decoded rfl, decoded rfl] at h; unfold told_ at h; exact differ (by decide +kernel) h
theorem loopShort_wrong2 : ¬Law { fns with loopShort := fun W p c s => told_ W (loop_ W p c false s) } := fun q => by have h := loopShort_det q (V one') 16 5 (st); dsimp only at h; unfold loopShort_ at h; rw [decoded rfl] at h; unfold told_ at h; exact differ (by decide +kernel) h
theorem loopShort_wrong3 : ¬Law { fns with loopShort := fun W p c s => (loopFlags_ W p c false s).map zero } := fun q => absurd (loopShort_det q (V one' 50 isDecode) 16 5 (st)) (by show some _ ≠ some _; decide +kernel)
end PyLean.CoreLibs.Rin
