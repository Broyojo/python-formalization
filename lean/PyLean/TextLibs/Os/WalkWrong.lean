import PyLean.TextLibs.Os.Fwalk
import PyLean.TextLibs.Os.DirsWrong

/-! The laws of walk, _fwalk and fwalk for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- For any number of turns the law, which reads the defaults itself; and when a number is enough, more change nothing. -/
def WalkLaw (p : Nat → V → Option V → Option V → Option V → M V) : Prop := (∀ n top topdown onerror fl t o f, Arg topdown (.bool true) t → Arg onerror .none o → Arg fl (.bool false) f → ∀ w s, WalkAt n top t o f w s (p n top topdown onerror fl w s)) ∧
  ∀ top topdown onerror fl, Settled fun n => p n top topdown onerror fl
theorem walk_here : WalkLaw walkA := ⟨fun _ _ _ _ _ _ _ _ h1 h2 h3 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact walk_iff.2 rfl, fun _ _ _ _ => settled fun n => walk_le n _ _ _ _⟩
def FwalkStepLaw (p : Nat → V → Bool → V → V → V → M V) : Prop := (∀ n stack b t o f w s, FwalkStepAt n stack b t o f w s (p n stack b t o f w s)) ∧ ∀ stack b t o f, Settled fun n => p n stack b t o f
theorem fwalkStep_here : FwalkStepLaw fwalkStep := ⟨fun _ _ _ _ _ _ _ _ => fwalkStep_iff.2 rfl, fun _ _ _ _ _ => settled fun n => fwalkStep_le n _ _ _ _ _⟩
def FwalkLaw (p : Nat → Option V → Option V → Option V → Option V → Option V → M V) : Prop :=
  (∀ n top topdown onerror fl dirfd a t o f d, Arg top (st ".") a → Arg topdown (.bool true) t → Arg onerror .none o → Arg fl (.bool false) f → Arg dirfd .none d → ∀ w s, FwalkAt n a t o f d w s (p n top topdown onerror fl dirfd w s)) ∧
  ∀ top topdown onerror fl dirfd, Settled fun n => p n top topdown onerror fl dirfd
theorem fwalk_here : FwalkLaw fwalkA := ⟨fun _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3, arg_iff.1 h4, arg_iff.1 h5]; exact fwalk_iff.2 rfl, fun _ _ _ _ _ => settled fun n => fwalk_le n _ _ _ _ _⟩
def WalksHere : Prop := WalkLaw walkA ∧ FwalkStepLaw fwalkStep ∧ FwalkLaw fwalkA
theorem walksHere : WalksHere := ⟨walk_here, fwalkStep_here, fwalk_here⟩

abbrev Ans := Except X V × (T → Option V)
def isT (v : V) (t : String) : Bool := v == st t
def arg0 (c : Call) : V := c.args.headD .none
/-- r (or .) has the directory d, the directory l, which is a link, and the file f; d and l are empty. over gives other answers. -/
def disk (over : Call → S → Option Ans := fun _ _ => none) : World := ⟨fun c s => match over c s with
  | some a => a
  | none =>
    let is (n : String) : Bool := c.fn == cs n
    let count (n : String) : Nat := (s.log.filter fun d => d.fn == cs n && (n == "new list" || d.args == c.args)).length
    let a := arg0 c
    (if is "fspath" then .ok a else if is "path.islink" then .ok (.obj 1) else if is "path.join" then .ok (.obj 2) else if is "path.samestat" then .ok (.obj 3)
     else if is "new list" then .ok (.obj (1000 + count "new list"))
     else if is "call" then (match c.args with
      | [.obj 1, .str p] => .ok (.bool (p.getLast? == some 108))
      | [.obj 2, .str p, .str _] => .ok (.str (p ++ cs "/"))
      | [.obj 3, _, _] => .ok (.bool true)
      | _ => .ok .none)
     else if is "scandir" then .ok (.obj (if isT a "r" || isT a "." || a == .int 1 then 5 else 6))
     else if is "__enter__" || is "iter" then .ok a
     else if is "next" then (if a == .obj 5 && count "next" < 3 then .ok (.obj (10 + count "next")) else .error (builtinX "StopIteration" [] []))
     else if is "is_dir" then .ok (.bool (a != .obj 12)) else if is "is_symlink" then .ok (.bool (a == .obj 11)) else if is "is_junction" then .ok (.bool false)
     else if is ".name" then .ok (if a == .obj 10 then st "d" else if a == .obj 11 then st "l" else st "f")
     else if is ".path" then .ok (if a == .obj 10 then st "r/d" else if a == .obj 11 then st "r/l" else st "r/f")
     else if is "stat" || is "entry.stat" then .ok (.obj 20) else if is "st.S_ISDIR" then .ok (.bool true) else if is "isinstance" then .ok (.bool false)
     else if is "open" then .ok (.int (if isT a "r" || isT a "." then 1 else if isT a "d" then 2 else 3))
     else .ok .none, s.attrs), fun _ _ => ([], none)⟩
/-- Another answer of n, for the arguments that q takes -/
def when_ (n : String) (q : List V → Bool) (r : Except X V) : Call → S → Option Ans := fun c s => if c.fn == cs n && q c.args then some (r, s.attrs) else none
def oe : Except X V := .error (builtinX "PermissionError" ["OSError"] [])
/-- The caller takes everything out of the first list. -/
def clears : Call → S → Option Ans := fun c s => if c.fn == cs "yield" then some (.ok .none, (s.put [(slot 1000, .nil), (slot 1001, .nil)]).attrs) else none
def flagS (l : List (String × V) := []) : S := have_ ([("os.O_RDONLY", .int 0), ("os.O_NONBLOCK", .int 2048)] ++ l)
/-- A function that sees another outside -/
def seeing (f : (Call → S → Ans) → Call → S → Ans) (m : M V) : M V := fun w s => m { w with run := f w.run } s
/-- An OSError of n is the answer v. -/
def calmed (n : String) (v : V) : (Call → S → Ans) → Call → S → Ans := fun r c s => match r c s with | (.error e, a) => if c.fn == cs n && e.is "OSError" then (.ok v, a) else (.error e, a) | x => x
def notSeen : (Call → S → Ans) → Call → S → Ans := fun r c s => if c.fn == cs "yield" then ((r c s).1, s.attrs) else r c s
def without (n : String) (m : M V) : M V := fun w s => match m w s with | (r, s) => (r, { s with log := s.log.filter fun c => c.fn != cs n })
/-- A StopIteration goes out as it is. -/
def stops (m : M V) : M V := tryX m ["RuntimeError"] fun _ => raise (builtinX "StopIteration" [] [])

theorem walk_wrong {p} (a t o f w) (d : look [] (p 9 a t o f w ab) ≠ look [] (walkA 9 a t o f w ab)) : ¬WalkLaw p :=
  fun L => law_wrong (fun _ _ _ => walk_iff) [] w ab d (L.1 9 a t o f _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w ab)
/-- It goes from the bottom by default. -/
theorem walk_wrong1 : ¬WalkLaw (fun n a t => walkA n a (some (dflt t (.bool false)))) := walk_wrong (st "r") none none none (disk) (by decide +kernel)
/-- Links are followed by default. -/
theorem walk_wrong2 : ¬WalkLaw (fun n a t o f => walkA n a t o (some (dflt f (.bool true)))) := walk_wrong (st "r") none none none (disk) (by decide +kernel)
/-- An error is told to nobody. -/
theorem walk_wrong3 : ¬WalkLaw (fun n a t _ f => walkA n a t none f) := walk_wrong (st "r") none (some (.obj 9)) none (disk (when_ "scandir" (fun _ => true) oe)) (by decide +kernel)
/-- What the caller does to the list of directories counts for nothing. -/
theorem walk_wrong4 : ¬WalkLaw (fun n a t o f => seeing notSeen (walkA n a t o f)) := walk_wrong (st "r") none none none (disk clears) (by decide +kernel)
/-- A StopIteration of the caller comes out as it is. -/
theorem walk_wrong5 : ¬WalkLaw (fun n a t o f => stops (walkA n a t o f)) := walk_wrong (st "r") none none none (disk (when_ "yield" (fun _ => true) (.error (builtinX "StopIteration" [] [])))) (by decide +kernel)
/-- The iterator of scandir is not closed. -/
theorem walk_wrong6 : ¬WalkLaw (fun n a t o f => without "__exit__" (walkA n a t o f)) := walk_wrong (st "r") none none none (disk) (by decide +kernel)
/-- An entry whose kind cannot be told is a directory. -/
theorem walk_wrong7 : ¬WalkLaw (fun n a t o f => seeing (calmed "is_dir" (.bool true)) (walkA n a t o f)) := walk_wrong (st "r") (some (.bool false)) none none (disk (when_ "is_dir" (· == [.obj 12]) oe)) (by decide +kernel)
/-- From the bottom: a directory of which is_symlink gives an error is a link. -/
theorem walk_wrong8 : ¬WalkLaw (fun n a t o f => seeing (calmed "is_symlink" (.bool true)) (walkA n a t o f)) := walk_wrong (st "r") (some (.bool false)) none none (disk (when_ "is_symlink" (· == [.obj 10]) oe)) (by decide +kernel)
/-- The sentinel is a true object like any other. -/
theorem walk_wrong9 : ¬WalkLaw (fun n a t o f => walkA n a t o (if f = some asFiles then some (.bool true) else f)) := walk_wrong (st "r") none none (some asFiles) (disk) (by decide +kernel)
/-- An OSError of scandir goes to the caller of the generator. -/
theorem walk_wrong10 : ¬WalkLaw (fun n a t o f w s => match walkA n a t o f w s with | (r, s) => (if s.log.any (fun c => c.fn == cs "scandir" && (w.run c { s with log := [] }).1 matches .error _) then oe else r, s)) :=
  walk_wrong (st "r") none none none (disk (when_ "scandir" (fun _ => true) oe)) (by decide +kernel)
/-- What walk itself has put on the stack has a mark of its own, in place of isinstance: a namedtuple that + gives is listed as a path. -/
theorem walk_wrong11 : ¬WalkLaw (fun n a t o f => seeing (fun r c s => if c.fn == cs "isinstance" then (.ok (.bool false), (r c s).2) else r c s) (walkA n a t o f)) :=
  walk_wrong (st "r") none none none (disk fun c s => (when_ "call" (fun a => a.head? == some (.obj 2)) (.ok (.obj 50)) c s).or ((when_ "+" (fun _ => true) (.ok (.obj 51)) c s).or (when_ "isinstance" (· == [.obj 51, .meth (cs "tuple")]) (.ok (.bool true)) c s))) (by decide +kernel)

theorem step_wrong {p} (l : List Act) (b t o f w) (d : look ["list 7"] (p 9 (.obj 7) b t o f w (flagS [("list 7", V.list (l.map Act.enc))])) ≠ look ["list 7"] (fwalkStep 9 (.obj 7) b t o f w (flagS [("list 7", V.list (l.map Act.enc))]))) : ¬FwalkStepLaw p :=
  fun L => law_wrong (fun _ _ _ => fwalkStep_iff) ["list 7"] w _ d (L.1 9 _ b t o f w _)
def rootA : Act := .walk (.bool true) .none (st "r") (st "r") .none
def lowA : Act := .walk (.bool false) (.int 1) (st "r/d") (st "d") .none
/-- Names are not encoded for a top of bytes. -/
theorem step_wrong1 : ¬FwalkStepLaw (fun n k _ => fwalkStep n k false) := step_wrong [rootA] true (.bool true) .none (.bool false) (disk) (by decide +kernel)
/-- An error below the root is told to nobody. -/
theorem step_wrong2 : ¬FwalkStepLaw (fun n k b t _ f => fwalkStep n k b t .none f) := step_wrong [lowA] false (.bool true) (.obj 9) (.bool false) (disk (when_ "open" (fun _ => true) oe)) (by decide +kernel)
/-- An error of the root goes to onerror too. -/
theorem step_wrong3 : ¬FwalkStepLaw (fun n k b t o f => tryX (fwalkStep n k b t o f) ["OSError"] fun e => tellError o e) := step_wrong [rootA] false (.bool true) (.obj 9) (.bool false) (disk (when_ "open" (fun _ => true) oe)) (by decide +kernel)
/-- An entry that has disappeared is one of the others: seen from the bottom, where the lists are on the stack. -/
theorem step_wrong4 : ¬FwalkStepLaw (fun n k b t o f => seeing (calmed "is_symlink" (.bool true)) (fwalkStep n k b t o f)) := fun L => by
  have d : look ["list 1001"] (seeing (calmed "is_symlink" (.bool true)) (fwalkStep 9 (.obj 7) false (.bool false) .none (.bool false)) (disk fun c s => (when_ "is_symlink" (fun _ => true) oe c s).or (when_ "is_dir" (· == [.obj 12]) oe c s)) (flagS [("list 7", V.list [rootA.enc])])) ≠
    look ["list 1001"] (fwalkStep 9 (.obj 7) false (.bool false) .none (.bool false) (disk fun c s => (when_ "is_symlink" (fun _ => true) oe c s).or (when_ "is_dir" (· == [.obj 12]) oe c s)) (flagS [("list 7", V.list [rootA.enc])])) := by decide +kernel
  exact law_wrong (fun _ _ _ => fwalkStep_iff) ["list 1001"] _ _ d (L.1 9 _ _ _ _ _ _ _)
/-- That another directory was opened than the one that was looked at does not matter. -/
theorem step_wrong5 : ¬FwalkStepLaw (fun n k b t o f => seeing (fun r c s => if c.fn == cs "call" && arg0 c == .obj 3 then (.ok (.bool true), (r c s).2) else r c s) (fwalkStep n k b t o f)) :=
  step_wrong [lowA] false (.bool true) .none (.bool false) (disk (when_ "call" (fun a => a.head? == some (.obj 3)) (.ok (.bool false)))) (by decide +kernel)
/-- An empty stack is the end. -/
theorem step_wrong6 : ¬FwalkStepLaw (fun n k b t o f => tryX (fwalkStep n k b t o f) ["IndexError"] fun _ => return .none) := step_wrong [] false (.bool true) .none (.bool false) (disk) (by decide +kernel)
/-- The descriptor is not put on the stack. -/
theorem step_wrong7 : ¬FwalkStepLaw (fun n k b t o f w s => match fwalkStep n k b t o f w s with
    | (r, s) => (r, s.put [(cs "list 7", V.list (((s.attrs (cs "list 7")).bind V.members).getD [] |>.filter fun v => match actOf v with | some (.close _) => false | _ => true))])) :=
  step_wrong [rootA] false (.bool true) .none (.bool false) (disk) (by decide +kernel)

theorem fwalk_wrong {p} (a t o f d w) (h : look [] (p 9 a t o f d w (flagS)) ≠ look [] (fwalkA 9 a t o f d w (flagS))) : ¬FwalkLaw p :=
  fun L => law_wrong (fun _ _ _ => fwalk_iff) [] w _ h (L.1 9 a t o f d _ _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w _)
/-- The default of top is the root of the file system. -/
theorem fwalk_wrong1 : ¬FwalkLaw (fun n a => fwalkA n (some (dflt a (st "/")))) := fwalk_wrong none none none none none (disk) (by decide +kernel)
/-- It goes from the bottom by default. -/
theorem fwalk_wrong2 : ¬FwalkLaw (fun n a t => fwalkA n a (some (dflt t (.bool false)))) := fwalk_wrong none none none none none (disk) (by decide +kernel)
/-- Links are followed by default. -/
theorem fwalk_wrong3 : ¬FwalkLaw (fun n a t o f => fwalkA n a t o (some (dflt f (.bool true)))) := fwalk_wrong none none none none none (disk) (by decide +kernel)
/-- dir_fd is dropped. -/
theorem fwalk_wrong4 : ¬FwalkLaw (fun n a t o f _ => fwalkA n a t o f none) := fwalk_wrong none none none none (some (.int 8)) (disk) (by decide +kernel)
/-- When the caller closes the generator, the descriptors stay open. -/
theorem fwalk_wrong5 : ¬FwalkLaw (fun n a t o f d w s => match fwalkA n a t o f d w s with | (.error e, s) => (.error e, { s with log := s.log.filter fun c => c.fn != cs "close" }) | r => r) :=
  fwalk_wrong none none none none none (disk (when_ "yield" (fun _ => true) (.error ⟨[cs "GeneratorExit", cs "BaseException", cs "object"], []⟩))) (by decide +kernel)
/-- onerror is dropped. -/
theorem fwalk_wrong6 : ¬FwalkLaw (fun n a t _ f d => fwalkA n a t none f d) := fwalk_wrong none none (some (.obj 9)) none none (disk (when_ "open" (fun a => a.head? == some (st "d")) oe)) (by decide +kernel)
/-- What the caller does to the list of directories counts for nothing. -/
theorem fwalk_wrong7 : ¬FwalkLaw (fun n a t o f d => seeing notSeen (fwalkA n a t o f d)) := fwalk_wrong none none none none none
  (disk fun c s => if c.fn == cs "yield" then some (.ok .none, (s.put [(slot 1001, .nil)]).attrs) else none) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
