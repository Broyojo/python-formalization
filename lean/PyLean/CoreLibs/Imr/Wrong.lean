import PyLean.CoreLibs.Imr.Proofs

/-! Functions that the law of Imr refuses, each with one change: one traceback in a small world is another one than the law leaves. -/

namespace PyLean.CoreLibs.Imr.Wrong
open PyLean.CoreLibs.Flp (T cs)

/-- An entry is a number. It is of importlib._bootstrap when it is from 20 on and of _bootstrap_external from 40 on, below it is another file; the last digit 9 is _call_with_frames_removed(). The exception 1 is an ImportError, 2 is none. -/
def W0 (verbose : Int := 0) : World Nat Nat where
  verbose := verbose
  isImportError e := e = 1
  filename b := if 40 ≤ b then cs "<frozen importlib._bootstrap_external>" else if 20 ≤ b then cs "<frozen importlib._bootstrap>" else cs "x.py"
  name b := if b % 10 = 9 then cs "_call_with_frames_removed" else cs "f"
def link (l : List Nat) (b : Nat) : Option Nat := match l with
  | [] => none
  | x :: l => if x = b then l.head? else link l b
def st (e : Nat) (l : List Nat) : St Nat Nat := ⟨some e, fun _ => l.head?, link l⟩
/-- The traceback of the exception that is set, and tb_next of these entries -/
def see (l : List Nat) (s : St Nat Nat) : Option Nat × Option (Option Nat) × List (Option Nat) := (s.exc, s.exc.map s.tb, l.map s.next)
theorem chain_link : ∀ (l : List Nat), l.Nodup → Chain (link l) l.head? l
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨n, h⟩ := List.nodup_cons.1 h
    refine ⟨rfl, ?_⟩
    rw [show link (x :: l) x = l.head? from if_pos rfl]
    exact chain_same (chain_link l h) fun b m => if_neg fun q => n (by rw [q]; exact m)
theorem refuse {F : Fns} (q : Law F) (v : Int) (e : Nat) (l : List Nat) (h : l.Nodup) : see l (F.trim (W0 v) l.length (st e l)) = see l (trim_ (W0 v) l.length (st e l)) :=
  congrArg (see l) (trim_det q (W0 v) l.length (st e l) fun _ _ => ⟨l, chain_link l h, Nat.le_refl _⟩)
/-- An ImportError of a program loses the frames of importlib between its own ones and at the end; another exception loses them only where the code of the module was run, and keeps those behind it. -/
theorem trim_use : see [1, 20, 29, 2, 41, 21] (trim_ (W0 0) 6 (st 1 [1, 20, 29, 2, 41, 21])) = (some 1, some (some 1), [some 2, some 29, some 2, none, some 21, none]) ∧
    see [1, 20, 29, 2, 41, 21] (trim_ (W0 0) 6 (st 2 [1, 20, 29, 2, 41, 21])) = (some 2, some (some 1), [some 2, some 29, some 2, some 41, some 21, none]) ∧
    see [20, 29, 21] (trim_ (W0 0) 3 (st 2 [20, 29, 21])) = (some 2, some (some 21), [some 29, some 21, none]) := by decide +kernel

/-! nothing with -v is dropped, each exception is an ImportError, no exception is, only the entry with the name goes, only _bootstrap is importlib, the whole run goes with a call in it, the exception is dropped, tb_next of what goes is cut -/
theorem trim_wrong1 : ¬Law { fns with trim := fun W => trim_ { W with verbose := 0 } } := fun q => absurd (refuse q 1 1 [20] (by decide)) (by decide +kernel)
theorem trim_wrong2 : ¬Law { fns with trim := fun W => trim_ { W with isImportError := fun _ => true } } := fun q => absurd (refuse q 0 2 [20] (by decide)) (by decide +kernel)
theorem trim_wrong3 : ¬Law { fns with trim := fun W => trim_ { W with isImportError := fun _ => false } } := fun q => absurd (refuse q 0 1 [20] (by decide)) (by decide +kernel)
/-- outer_link is always the link to the entry itself. -/
def loop' {E B : Type} [DecidableEq B] (W : World E B) (always : Bool) : Nat → Option B → Link B → Option B → (B → Option B) → Option B × (B → Option B)
  | n + 1, some tb, prev, base, next =>
    if inImportlib_ W tb = true ∧ (always = true ∨ W.name tb = cs "_call_with_frames_removed") then
      loop' W always n (next tb) prev (set_ prev (next tb) base next).1 (set_ prev (next tb) base next).2
    else loop' W always n (next tb) (.of tb) base next
  | _, _, _, base, next => (base, next)
theorem trim_wrong4 : ¬Law { fns with trim := fun {E B} _ _ W n s => match s.exc with | none => s | some e => if W.verbose ≠ 0 then s else let r := loop' W (W.isImportError e) n (s.tb e) .base (s.tb e) s.next; { s with tb := fun x => if x = e then r.1 else s.tb x, next := r.2 } } := fun q => absurd (refuse q 0 2 [20, 29] (by decide)) (by decide +kernel)
theorem trim_wrong5 : ¬Law { fns with trim := fun W => trim_ { W with filename := fun b => if W.filename b = cs "<frozen importlib._bootstrap_external>" then [] else W.filename b } } := fun q => absurd (refuse q 0 1 [41] (by decide)) (by decide +kernel)
theorem trim_wrong6 : ¬Law { fns with trim := fun W => trim_ { W with name := fun b => if W.name b = cs "f" then cs "_call_with_frames_removed" else W.name b } } := fun q => absurd (refuse q 0 2 [20, 29, 21] (by decide)) (by decide +kernel)
theorem trim_wrong7 : ¬Law { fns with trim := fun W n s => { trim_ W n s with exc := none } } := fun q => absurd (refuse q 0 1 [1] (by decide)) (by decide +kernel)
/-- "<frozen importlib>" is the name of no file of importlib. -/
theorem trim_wrong8 : ¬Law { fns with trim := fun W => trim_ { W with filename := fun b => if W.filename b = cs "<frozen importlib._bootstrap>" then cs "<frozen importlib>" else W.filename b } } := fun q => absurd (refuse q 0 1 [1, 20] (by decide)) (by decide +kernel)
end PyLean.CoreLibs.Imr.Wrong
