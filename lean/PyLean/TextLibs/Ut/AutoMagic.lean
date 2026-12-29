import PyLean.TextLibs.Ut.PatchEnter

/-! Lib/unittest/mock.py: MagicMixin._mock_set_magics, with its law -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The type that makes v unhashable: a list, a dict or a bytearray, also as a member of a tuple. An object with a name of its own (newV) goes by what it is. -/
def noHash : V → Option T
  | .dict (.cons (.int _) (.cons (.int _) (.cons v .nil))) => match v with | .dict (.dict _) | .cons _ _ | .nil => some (cs "list") | .dict _ => some (cs "dict") | _ => none
  | .dict (.dict _) => some (cs "list")
  | .dict (.cons (.meth b) _) => if b = cs "bytearray" then some b else none
  | .dict _ => some (cs "dict")
  | .cons h t => match noHash h with | some n => some n | none => noHash t
  | _ => none
/-- `set.intersection(l)` hashes the members of l ... -/
def bareHashX (_ : V) (n : T) : X := typeX (cs "unhashable type: '" ++ (n ++ cs "'"))
/-- ... and so does `set(l)`, which has another message. -/
def setHashX (v : V) (n : T) : X := typeX (cs "cannot use '" ++ ((match v with | .cons _ _ => cs "tuple" | _ => n) ++ (cs "' as a set element (unhashable type: '" ++ (n ++ cs "')"))))
def hashAll (x : V → T → X) : List V → M Unit | [] => return () | v :: l => match noHash v with | some n => raise (x v n) | none => hashAll x l
def HashAll {β : Type} (x : V → T → X) (s : S) (y : R β) (K : Prop) : List V → Prop | [] => K | v :: l => (∀ n, noHash v = some n → y = (.error (x v n), s)) ∧ (noHash v = none → HashAll x s y K l)
theorem hashAll_iff {β : Type} {x w s} {y : R β} {K} {k : Unit → S → R β} (h : K ↔ y = k () s) : ∀ {l}, HashAll x s y K l ↔ y = Then (hashAll x l w s) k
  | [] => h
  | v :: l => by
    unfold HashAll hashAll; rw [opt_iff]
    cases noHash v with
    | none => exact hashAll_iff h
    | some n => exact Iff.rfl
/-- The hashing in `all.intersection(l)` (Objects/setobject.c:1762-1778): it stops when each member of all has been found. got has those that were found. -/
def meetAll (all : List T) : List V → List T → M Unit
  | [], _ => return ()
  | v :: l, got => match noHash v with
    | some n => raise (bareHashX v n)
    | none => if (∃ t ∈ all, v = .str t ∧ t ∉ got) then (if all.length ≤ got.length + 1 then return () else meetAll all l (textOf v :: got)) else meetAll all l got
where textOf : V → T | .str t => t | _ => []
def MeetAll {β : Type} (all : List T) (s : S) (y : R β) (K : Prop) : List V → List T → Prop
  | [], _ => K
  | v :: l, got => (∀ n, noHash v = some n → y = (.error (builtinX "TypeError" [] (cs "unhashable type: '" ++ (n ++ cs "'"))), s)) ∧ (noHash v = none →
    ((∃ t ∈ all, v = .str t ∧ t ∉ got) → (all.length ≤ got.length + 1 → K) ∧ (¬all.length ≤ got.length + 1 → MeetAll all s y K l (meetAll.textOf v :: got))) ∧ (¬(∃ t ∈ all, v = .str t ∧ t ∉ got) → MeetAll all s y K l got))
theorem meetAll_iff {β : Type} {all w s} {y : R β} {K} {k : Unit → S → R β} (h : K ↔ y = k () s) : ∀ {l got}, MeetAll all s y K l got ↔ y = Then (meetAll all l got w s) k
  | [], _ => h
  | v :: l, got => by
    unfold MeetAll meetAll; rw [opt_iff]
    cases noHash v with
    | none => simp only [ite_run, then_ite]; exact if_iff (if_iff h (meetAll_iff h)) (meetAll_iff h)
    | some n => exact Iff.rfl
/-- `for entry in remove_magics` -/
def dropAll (o : V) : List T → M Unit
  | [] => return ()
  | n :: l => do let d ← readP (← call "type" [o]) "__dict__"; if (← inM (.str n) d) = true then do let _ ← call "delattr" [o, .str n]; dropAll o l else dropAll o l
def DropAll {β : Type} (o : V) (w : World) (y : R β) (K : S → Prop) : List T → S → Prop
  | [], s => K s
  | n :: l, s => On (w.ask "type" [o] s) y fun c s => ReadP c "__dict__" w s y fun d s => InAt (.str n) d w s y fun b s => (b = true → On (w.ask "delattr" [o, .str n] s) y fun _ s => DropAll o w y K l s) ∧ (¬b = true → DropAll o w y K l s)
theorem dropAll_iff {β : Type} {o w} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : ∀ {l s}, DropAll o w y K l s ↔ y = Then (dropAll o l w s) k
  | [], _ => h _
  | n :: l, _ => by unfold DropAll dropAll; simp only [bind_run, ite_run, then_then, then_ite]; exact on_iff fun _ _ => readP_iff fun _ _ => in_iff fun _ _ => if_iff (on_iff fun _ _ => dropAll_iff h) (dropAll_iff h)
/-- `for entry in these_magics` -/
def putProxies (o c : V) : List T → M V | [] => return .none | n :: l => do let p ← call "MagicProxy" [.str n, o]; let _ ← call "setattr" [c, .str n, p]; putProxies o c l
def PutProxies (o c : V) (w : World) (y : R V) : List T → S → Prop
  | [], s => y = (.ok .none, s)
  | n :: l, s => On (w.ask "MagicProxy" [.str n, o] s) y fun p s => On (w.ask "setattr" [c, .str n, p] s) y fun _ s => PutProxies o c w y l s
theorem putProxies_iff {o c w y} : ∀ {l s}, PutProxies o c w y l s ↔ y = putProxies o c l w s
  | [], _ => Iff.rfl
  | n :: l, _ => by unfold PutProxies putProxies; simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => putProxies_iff
/-- These names that the class has not -/
def putNew (o : V) (these : List T) : M V := do
  let l ← iterM (← readP (← call "type" [o]) "__dict__"); let _ ← hashAll setHashX l
  putProxies o (← call "type" [o]) (these.filter fun n => .str n ∉ l)
def PutNew (o : V) (these : List T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s) y fun c s => ReadP c "__dict__" w s y fun d s => Iter d w s y fun l s => HashAll setHashX s y
  (On (w.ask "type" [o] s) y fun c s => PutProxies o c w y (these.filter fun n => .str n ∉ l) s) l
theorem putNew_iff {o t w s y} : PutNew o t w s y ↔ y = putNew o t w s := by
  unfold PutNew putNew; simp only [bind_run]; exact on_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ => hashAll_iff (on_iff fun _ _ => putProxies_iff)
/-- a is _magics and b _async_method_magics, each as the list of its members. -/
def theMagics (a b : List T) (o : V) : M V := do
  let all := a ++ b.filter (· ∉ a)
  if (← getOr o "_mock_methods" .none) ≠ .none then do
    let l ← iterM (← readP o "_mock_methods"); let _ ← meetAll all l []
    let these := all.filter fun n => .str n ∈ l
    let _ ← dropAll o (all.filter (· ∉ these)); putNew o these
  else putNew o all
def TheMagicsAt (a b : List T) (o : V) (w : World) (s : S) (y : R V) : Prop := ∀ all, all = a ++ b.filter (· ∉ a) → GetOr o "_mock_methods" .none w s y fun m s =>
  (m ≠ .none → ReadP o "_mock_methods" w s y fun m s => Iter m w s y fun l s => MeetAll all s y (DropAll o w y (PutNew o (all.filter fun n => .str n ∈ l) w · y) (all.filter fun n => .str n ∉ l) s) l []) ∧
  (¬m ≠ .none → PutNew o all w s y)
theorem theMagics_iff {a b o w s y} : TheMagicsAt a b o w s y ↔ y = theMagics a b o w s := by
  unfold TheMagicsAt theMagics; rw [one_iff fun _ => Iff.rfl]; simp only [bind_run, ite_run]
  refine getOr_iff fun _ _ => if_iff (readP_iff fun _ _ => iter_iff fun l _ => meetAll_iff ?_) putNew_iff
  have e : (a ++ b.filter (· ∉ a)).filter (fun n => decide (V.str n ∉ l)) = (a ++ b.filter (· ∉ a)).filter (fun n => decide (n ∉ (a ++ b.filter (· ∉ a)).filter fun n => decide (V.str n ∈ l))) :=
    List.filter_congr fun n h => by simp only [List.mem_filter, h, decide_eq_true_eq, true_and]
  simp only [e]; exact dropAll_iff fun _ => putNew_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut
