import PyLean.TextLibs.Tf.SpoolSpec
import PyLean.TextLibs.Sh.Laws

/-! Laws of Lib/tempfile.py that do not speak of its code -/

namespace PyLean.TextLibs.Tf

open PyLean PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries tries_ok tries_error tries_congr cs)

section
variable {U O : Type}

/-! ### SpooledTemporaryFile -/

/-- What a file is for a law: its contents and its position -/
structure Stream where
  data : T
  pos : Nat
  deriving DecidableEq
/-- `write(b)` at the position: nothing for no bytes; else zeros up to it if it is after the end, and `b` in place of what is there -/
def Stream.write (f : Stream) (b : T) : Stream := if b = [] then f else ⟨(f.data ++ List.replicate (f.pos - f.data.length) 0).take f.pos ++ b ++ f.data.drop (f.pos + b.length), f.pos + b.length⟩
/-- A file in memory and a real one in a world: `file s` is the file of the object, `spool s` whether it is rolled over, and `stream s f` what the object `f` is. A new file is empty; a value, a position and the bytes that are given are those of
the file; no other step changes any of that. -/
structure Files (W : World U O) (me old new args : O) (file : U → O) (rolled : U → Bool) (stream : U → O → Stream) (bytes : O → T) (at_ : O → Nat) : Prop where
  ne : new ≠ old
  rolledIs : ∀ s, ∃ r, W.attr "_rolled" me s = (.ok r, s) ∧ W.truth r s = (.ok (rolled s), s)
  fileIs : ∀ s, W.attr "_file" me s = (.ok (file s), s)
  argsIs : ∀ s, W.attr "_TemporaryFileArgs" me s = (.ok args, s)
  make : ∀ s, ∃ s', W.call "TemporaryFile(**_)" [args] s = (.ok new, s') ∧ stream s' old = stream s old ∧ stream s' new = ⟨[], 0⟩
  setFile : ∀ s, ∃ s', W.setattr "_file" me new s = (.ok (), s') ∧ file s' = new ∧ stream s' = stream s
  forget : ∀ s, ∃ x s', W.call "del _._TemporaryFileArgs" [me] s = (.ok x, s') ∧ file s' = file s ∧ stream s' = stream s
  tell : ∀ s, ∃ p, W.call "_.tell()" [old] s = (.ok p, s) ∧ at_ p = (stream s old).pos
  buffer : ∀ s, W.test "hasattr(_, 'buffer')" [new] s = (.ok false, s)
  value : ∀ s, ∃ v, W.call "_.getvalue()" [old] s = (.ok v, s) ∧ bytes v = (stream s old).data
  write : ∀ s v, ∃ x s', W.call "_.write(_)" [new, v] s = (.ok x, s') ∧ file s' = file s ∧ stream s' new = (stream s new).write (bytes v)
  seek : ∀ s p, ∃ x s', W.call "_.seek(_, _)" [new, p, W.int 0] s = (.ok x, s') ∧ file s' = file s ∧ stream s' new = ⟨(stream s new).data, at_ p⟩
  setRolled : ∀ s, ∃ s', W.setattr "_rolled" me (W.bool true) s = (.ok (), s') ∧ file s' = file s ∧ stream s' = stream s ∧ rolled s' = true
/-- After `rollover` the file of the object, a new one if it was not rolled over before, has the same contents and the same position as before, also a position after the end. -/
theorem rollover_same {W : World U O} {self old new args : O} {file : U → O} {rolled : U → Bool} {stream : U → O → Stream} {bytes : O → T} {at_ : O → Nat} (F : Files W self old new args file rolled stream bytes at_) (s : U)
    (h : rolled s = false → file s = old) : ∃ s', rollover W self s = (.ok (), s') ∧ stream s' (file s') = stream s (file s) ∧ rolled s' = true ∧ (rolled s = false → file s' = new) := by
  suffices H : Tries (rollover W self s) (fun _ s' => stream s' (file s') = stream s (file s) ∧ rolled s' = true ∧ (rolled s = false → file s' = new)) fun _ _ => False by
    rcases x : rollover W self s with ⟨e | ⟨⟩, s'⟩
    · rw [x, tries_error] at H; exact H.elim
    · rw [x, tries_ok] at H; exact ⟨s', rfl, H⟩
  unfold rollover; push []
  obtain ⟨r, h1, h2⟩ := F.rolledIs s
  refine tries_step h1 (tries_step h2 ?_)
  cases hr : rolled s with
  | true => simp only [ite_true]; exact ⟨trivial, trivial, fun h => nomatch h⟩
  | false =>
    have ho := h hr
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨s1, h3, o1, n1⟩ := F.make s
    obtain ⟨s2, h4, f2, e2⟩ := F.setFile s1
    obtain ⟨_, s3, h5, f3, e3⟩ := F.forget s2
    obtain ⟨p, h6, hp⟩ := F.tell s3
    obtain ⟨v, h7, hv⟩ := F.value s3
    obtain ⟨_, s4, h8, f4, e4⟩ := F.write s3 v
    obtain ⟨_, s5, h9, f5, e5⟩ := F.seek s4 p
    obtain ⟨s6, h10, f6, e6, r6⟩ := F.setRolled s5
    refine tries_step (F.fileIs s) (tries_step (F.argsIs s) (tries_step h3 (tries_step h4 (tries_step h5 ?_))))
    rw [ho]
    refine tries_step h6 (tries_step (F.buffer s3) ?_)
    simp only [Bool.false_eq_true, ite_false]
    refine tries_step h7 (tries_step h8 (tries_step h9 (tries_step h10 ?_)))
    have hf : file s6 = new := by rw [f6, f5, f4, f3, f2]
    refine ⟨?_, r6, fun _ => hf⟩
    rw [hf, e6, e5, e4, e3, e2, n1, hv, hp, e3, e2, o1]
    unfold Stream.write; split
    · rename_i e; rw [← e]
    · simp

/-- A world where the assumptions hold -/
inductive Thing where
  | self | old | new | args | none | bytes (b : T) | num (n : Nat) | flag (b : Bool)
structure Mem where
  file : Thing
  rolled : Bool
  old : Stream
  new : Stream
def Mem.stream (m : Mem) : Thing → Stream | .new => m.new | .old => m.old | _ => ⟨[], 0⟩
def Mem.put (m : Mem) (f : Thing) (x : Stream) : Mem := match f with | .new => { m with new := x } | .old => { m with old := x } | _ => m
def bytesOf : Thing → T | .bytes b => b | _ => []
def numOf : Thing → Nat | .num n => n | _ => 0
def memWorld : World Mem Thing where
  none := .none
  bool := .flag
  int n := .num n.toNat
  str := .bytes
  tup _ := .none
  lst _ := .none
  glob _ := .none
  clo _ _ := .none
  exc _ _ := .none
  isNone o := match o with | .none => true | _ => false
  isNone_none := rfl
  same _ _ := false
  isExc _ _ := false
  attr n _ := fun m => (.ok (if n = "_rolled" then .flag m.rolled else if n = "_file" then m.file else .args), m)
  setattr n _ v := fun m => (.ok (), if n = "_file" then { m with file := v } else match v with | .flag b => { m with rolled := b } | _ => m)
  call n a := fun m =>
    if n = "TemporaryFile(**_)" then (.ok .new, { m with new := ⟨[], 0⟩ }) else
    match a with
    | [f] => (.ok (if n = "_.tell()" then .num (m.stream f).pos else .bytes (m.stream f).data), m)
    | [f, .bytes b] => (.ok .none, m.put f ((m.stream f).write b))
    | [f, p, _] => (.ok .none, m.put f ⟨(m.stream f).data, numOf p⟩)
    | _ => (.ok .none, m)
  num _ _ := pure 0
  test _ _ := pure false
  callKw _ _ _ := pure .none
  truth o := pure (match o with | .flag b => b | _ => true)
  text _ := pure []
  repr _ := pure []
  items _ := pure []
  pair _ := pure (.none, .none)
  triple _ := pure (.none, .none, .none)
  next _ := pure none
  out := .none
theorem memFiles : Files memWorld .self .old .new .args Mem.file Mem.rolled Mem.stream bytesOf numOf where
  ne h := by cases h
  rolledIs s := ⟨_, rfl, rfl⟩
  fileIs _ := rfl
  argsIs _ := rfl
  make _ := ⟨_, rfl, rfl, rfl⟩
  setFile _ := ⟨_, rfl, rfl, rfl⟩
  forget _ := ⟨_, _, rfl, rfl, rfl⟩
  tell _ := ⟨_, rfl, rfl⟩
  buffer _ := rfl
  value _ := ⟨_, rfl, rfl⟩
  write s v := by cases v <;> exact ⟨_, _, rfl, rfl, rfl⟩
  seek _ p := by cases p <;> exact ⟨_, _, rfl, rfl, rfl⟩
  setRolled _ := ⟨_, rfl, rfl, rfl, rfl⟩

/-! ### Names -/

/-- Whatever the outside does, `_mkstemp_inner` tries at most `n` names: `count` goes up by one with each `os.open` and by nothing else. -/
theorem mkstemp_tries (W : World U O) (count : U → Nat) (hc : ∀ n a s, count (W.call n a s).2 ≤ count s + if n = "_os.open(_, _, _)" then 1 else 0) (ht : ∀ n a s, count (W.test n a s).2 ≤ count s) (hb : ∀ o s, count (W.truth o s).2 ≤ count s)
    (n : Nat) (dir pre suf flags t : O) (s : U) : count (mkstempInner W n dir pre suf flags t s).2 ≤ count s + n := by
  suffices H : Tries (mkstempInner W n dir pre suf flags t s) (fun _ s' => count s' ≤ count s + n) fun _ s' => count s' ≤ count s + n by
    rcases x : mkstempInner W n dir pre suf flags t s with ⟨e | a, s'⟩ <;> rw [x] at H
    · rwa [tries_error] at H
    · rwa [tries_ok] at H
  have C {m : String} {a : List O} {s : U} {k h : O → U → Prop} (hm : m ≠ "_os.open(_, _, _)") (K : ∀ x s', count s' ≤ count s → k x s') (H : ∀ x s', count s' ≤ count s → h x s') : Tries (W.call m a s) k h := by
    have := hc m a s; rw [ite_eq_right hm] at this
    exact tries_of (fun x s' e => K x s' (by rwa [e] at this)) fun x s' e => H x s' (by rwa [e] at this)
  have pass (names dir : O) (i : Nat) (s : U) (k : Unit ⊕ O → U → Prop) (h : O → U → Prop) (K : ∀ x s', count s' ≤ count s + 1 → k x s') (H : ∀ x s', count s' ≤ count s + 1 → h x s') : Tries (stempPass W n names dir pre suf flags () i s) k h := by
    unfold stempPass nextFile; push []
    refine C (by decide) (fun a s1 h1 => C (by decide) (fun b s2 h2 => C (by decide) (fun c s3 h3 => C (by decide) (fun d s4 h4 => C (by decide) (fun _ s5 h5 => ?_) ?_) ?_) ?_) ?_) ?_
    all_goals try exact fun x s' h' => H x s' (by omega)
    rw [attempt_is]; push []
    have o := hc "_os.open(_, _, _)" [d, flags, W.int 384] s5; rw [ite_eq_left rfl] at o
    refine tries_of (fun x s' e => K _ _ (by rw [e] at o; simp only at o; omega)) fun x s' e => ?_
    have o : count s' ≤ count s5 + 1 := by rwa [e] at o
    unfold Retry; dsimp only [Exc]
    split
    · exact K _ _ (by omega)
    · split
      · unfold NtDir; dsimp only [Go, Asks]
        have t1 := ht "_os.name == 'nt'" [] s'
        have fin (b : Bool) (s2 : U) (h2 : count s2 ≤ count s') : if b = true ∧ i + 1 < n then k (.inl ()) s2 else h x s2 := by split; exact K _ _ (by omega); exact H _ _ (by omega)
        refine tries_of (fun b s1 e => ?_) fun _ s1 e => H _ _ (by rw [e] at t1; simp only at t1; omega)
        have t1 : count s1 ≤ count s' := by rwa [e] at t1
        cases b with
        | false => exact fin false s1 t1
        | true =>
          refine C (by decide) (fun y s2 h2 => ?_) fun _ s2 h2 => H _ _ (by omega)
          have t2 := hb y s2
          exact tries_of (fun b s3 e => fin b s3 (by rw [e] at t2; simp only at t2; omega)) fun _ s3 e => H _ _ (by rw [e] at t2; simp only at t2; omega)
      · exact H _ _ (by omega)
  have loop (names dir : O) : ∀ (l : List Nat) (s : U) (k : Option O → U → Prop) (h : O → U → Prop), (∀ x s', count s' ≤ count s + l.length → k x s') → (∀ x s', count s' ≤ count s + l.length → h x s') → Tries (seekX (stempPass W n names dir pre suf flags) l () s) k h := by
    intro l
    induction l with
    | nil => intro s k h K _; unfold seekX; rw [tries_pure]; exact K _ _ (Nat.le_add_right _ _)
    | cons i l ih =>
      intro s k h K H
      unfold seekX; rw [tries_bind]
      refine pass names dir i s _ _ (fun x s' h' => ?_) fun x s' h' => H _ _ (by simp only [List.length_cons]; omega)
      cases x with
      | inl u => exact ih s' k h (fun x s'' h'' => K _ _ (by simp only [List.length_cons]; omega)) fun x s'' h'' => H _ _ (by simp only [List.length_cons]; omega)
      | inr a => rw [tries_pure]; exact K _ _ (by simp only [List.length_cons]; omega)
  have fin (names dir : O) (s1 : U) (h1 : count s1 ≤ count s) : Tries (seekX (stempPass W n names dir pre suf flags) (List.range n) () s1) (fun a s2 => Tries (orNone W "No usable temporary file name found" a s2) (fun _ s' => count s' ≤ count s + n) fun _ s' => count s' ≤ count s + n)
      fun _ s' => count s' ≤ count s + n := by
    refine loop names dir _ s1 _ _ (fun x s2 h2 => ?_) fun x s2 h2 => by rw [List.length_range] at h2; omega
    rw [List.length_range] at h2
    rw [← orNone_is]; unfold OrNone; cases x <;> (dsimp only; omega)
  unfold mkstempInner namesFor; push []
  refine C (by decide) (fun d s1 h1 => C (by decide) (fun l s2 h2 => ?_) fun _ _ _ => by omega) fun _ _ _ => by omega
  split
  · exact C (by decide) (fun l s3 h3 => fin l d s3 (by omega)) fun _ _ _ => by omega
  · exact fin l d s2 (by omega)
end
end PyLean.TextLibs.Tf
