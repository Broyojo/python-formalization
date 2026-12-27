import PyLean.TextLibs.Lh.Small

/-! `RotatingFileHandler`: the mirrored `emit`, `shouldRollover`, `doRollover`, `rotate` and `rotation_filename`, run in a directory, do what `emitL` does with a list of files. -/

set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lh

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs bind_run pure_run raise_run)

/-- The directory: what is in the file with each number, record by record; whether the handler has its file open; and what is left of a `range` -/
structure Dir where
  file : Nat → Option (List Rc) := fun _ => none
  opened : Bool := false
  it : Nat := 0
def total (l : List Rc) : Nat := (l.map (·.bytes)).sum
def Dir.put (s : Dir) (i : Nat) (x : Option (List Rc)) : Dir := { s with file := fun j => if j = i then x else s.file j }
/-- `os.rename` of the file `i` to `j`, which writes over what is there -/
def Dir.move (s : Dir) (i j : Nat) : Dir := { s with file := fun x => if x = i then none else if x = j then s.file i else s.file x }
/-- `open(path, 'a')`: the file is made if it is not there. -/
def Dir.open_ (s : Dir) : Dir := s.put 0 (some ((s.file 0).getD []))
/-- The steps of the files, for the limit `m`, the count `c` and the option `delay`. `tell()` gives the size in bytes. -/
def dirW (m c : Nat) (delay : Bool) : World Dir X := { empty Dir with
  attr := fun n o => match n, o with
    | "stream", .o 0 => fun s => (.ok (if s.opened then .o 1 else .none), s)
    | "maxBytes", .o 0 => pure (.int m)
    | "backupCount", .o 0 => pure (.int c)
    | "baseFilename", .o 0 => pure (.file 0)
    | "delay", .o 0 => pure (.bool delay)
    | "namer", .o 0 | "rotator", .o 0 => pure .none
    | _, _ => odd
  setattr := fun n o v => match n, o, v with
    | "stream", .o 0, .none => fun s => (.ok (), { s with opened := false })
    | "stream", .o 0, .o 1 => fun s => (.ok (), { s with opened := true })
    | _, _, _ => odd
  call := fun n a => match n, a with
    | "_._open()", [.o 0] => fun s => (.ok (.o 1), s.open_)
    | "_.close()", [.o 1] => pure .none
    | "_.tell()", [.o 1] => fun s => (.ok (.int (total ((s.file 0).getD []))), s)
    | "_.format(_)", [.o 0, .rc r] => pure (.msg r)
    | "_ % _", [.str t, .msg r] => if t = cs "%s\n" then pure (.line r) else odd
    | "_ % _", [.str t, .pair (.file 0) (.int i)] => if t = cs "%s.%d" then pure (.file i.toNat) else odd
    | "_ + _", [.file 0, .str t] => if t = cs ".1" then pure (.file 1) else odd
    | "os.path.exists(_)", [.file i] => fun s => (.ok (.bool (s.file i).isSome), s)
    | "os.path.isfile(_)", [.file i] => fun s => (.ok (.bool (s.file i).isSome), s)
    | "os.remove(_)", [.file i] => fun s => (.ok .none, s.put i none)
    | "os.rename(_, _)", [.file i, .file j] => fun s => (.ok .none, s.move i j)
    | "range(_, _, _)", [.int a, .int 0, .int (-1)] => pure (.rng a.toNat)
    | "iter(_)", [.rng a] => fun s => (.ok (.o 2), { s with it := a })
    | "logging.FileHandler.emit(_, _)", [.o 0, .rc r] => fun s => (.ok .none, { s.put 0 (some ((s.file 0).getD [] ++ [r])) with opened := true })
    | n, a => ints n a odd
  num := fun n a => match n, a with
    | "len(_)", [.line r] => pure r.chars
    | _, _ => odd
  test := fun n a => match n, a with
    | "callable(_)", [v] => pure (!v.isNone)
    | n, a => (empty Dir).test n a
  next := fun o => match o with
    | .o 2 => fun s => match s.it with | 0 => (.ok none, s) | i + 1 => (.ok (some (.int (i + 1))), { s with it := i })
    | _ => odd }
/-- With the methods of the handler: `rotation_filename` and `rotate`, then `shouldRollover` and `doRollover` over these -/
def dirW1 (m c : Nat) (delay : Bool) : World Dir X := { dirW m c delay with call := fun n a => match n, a with
  | "_.rotation_filename(_)", [h, x] => rotationFilename (dirW m c delay) (h, x)
  | "_.rotate(_, _)", [h, x, y] => do rotate (dirW m c delay) (h, x, y); return .none
  | n, a => (dirW m c delay).call n a }
def dirW2 (m c : Nat) (delay : Bool) (n : Nat) : World Dir X := { dirW1 m c delay with call := fun k a => match k, a with
  | "_.shouldRollover(_)", [h, r] => sizeShould (dirW1 m c delay) (h, r)
  | "_.doRollover()", [h] => do sizeRollover (dirW1 m c delay) n h; return .none
  | k, a => (dirW1 m c delay).call k a }

/-! ### The names of the backups -/

/-- The file `i` becomes the file `i + 1`, if it is there. -/
def Dir.up (s : Dir) (i : Nat) : Dir := if (s.file i).isSome then s.move i (i + 1) else s
theorem name_run (m c : Nat) (d : Bool) (i : Nat) (s : Dir) : (dirW1 m c d).call "_.rotation_filename(_)" [.o 0, .file i] s = (.ok (.file i), s) := rfl
theorem shift_run (m c : Nat) (d : Bool) (i : Nat) (s : Dir) : shift (dirW1 m c d) (.o 0) (.int i) s = (.ok (), s.up i) := by
  have e : ((i : Int) + 1).toNat = i + 1 := by omega
  have n1 : numbered (dirW1 m c d) (.o 0) (.int i) s = (.ok (.file i), s) := rfl
  have n2 : (dirW1 m c d).call "_ % _" [(dirW1 m c d).s "%s.%d", (dirW1 m c d).tup [.file 0, .int ((i : Int) + 1)]] s = (.ok (.file (i + 1)), s) := by
    show (Except.ok (X.file ((i : Int) + 1).toNat), s) = _; rw [e]
  have b (s : Dir) : (dirW1 m c d).attr "baseFilename" (.o 0) s = (.ok (.file 0), s) := rfl
  have p (s : Dir) : (dirW1 m c d).call "_ + _" [.int i, (dirW1 m c d).int 1] s = (.ok (.int ((i : Int) + 1)), s) := rfl
  have ex (j : Nat) (s : Dir) : asks (dirW1 m c d) "os.path.exists(_)" [.file j] s = (.ok (s.file j).isSome, s) := rfl
  have rm (j : Nat) (s : Dir) : do_ (dirW1 m c d) "os.remove(_)" [.file j] s = (.ok (), s.put j none) := rfl
  have mv (j k : Nat) (s : Dir) : do_ (dirW1 m c d) "os.rename(_, _)" [.file j, .file k] s = (.ok (), s.move j k) := rfl
  unfold shift
  simp only [bind_run, n1, b, p, n2, name_run, ex, ite_run, rm, mv, pure_run]
  unfold Dir.up
  cases h : s.file i with
  | none => simp
  | some x =>
    cases h' : s.file (i + 1) with
    | none => simp
    | some y =>
      simp only [Option.isSome_some, ite_true]
      refine congrArg (Prod.mk _) ?_
      unfold Dir.move Dir.put
      congr 1; funext j
      by_cases a : j = i <;> by_cases b : j = i + 1 <;> simp [a, b]
/-- The files `n`, `n - 1`, ..., 1 one after the other -/
def Dir.ups (s : Dir) : Nat → Dir
  | 0 => s
  | n + 1 => (s.up (n + 1)).ups n
theorem up_it (s : Dir) (i n : Nat) : ({ s with it := n } : Dir).up i = { s.up i with it := n } := by unfold Dir.up Dir.move; cases s.file i <;> rfl
theorem ups_it (n k : Nat) : ∀ s : Dir, ({ s with it := k } : Dir).ups n = { s.ups n with it := k } := by
  induction n with
  | zero => intro s; rfl
  | succ n ih => intro s; unfold Dir.ups; rw [up_it, ih]
theorem loop_run (m c : Nat) (d : Bool) : ∀ (a n : Nat) (s : Dir), a < n → s.it = a → forX (dirW1 m c d) (fun (_ : Unit) i => shift (dirW1 m c d) (.o 0) i) (.o 2) n () s = (.ok (), { s.ups a with it := 0 }) := by
  intro a; induction a with
  | zero =>
    intro n s h e
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have nx : (dirW1 m c d).next (.o 2) s = (.ok none, s) := by show (match s.it with | 0 => _ | i + 1 => _) = _; rw [e]
    unfold forX whileX; simp only [bind_run, nx, pure_run]; unfold Dir.ups; cases s; simp only at e; subst e; rfl
  | succ a ih =>
    intro n s h e
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have nx : (dirW1 m c d).next (.o 2) s = (.ok (some (.int ((a : Int) + 1))), { s with it := a }) := by show (match s.it with | 0 => _ | i + 1 => _) = _; rw [e]
    have sh := shift_run m c d (a + 1) { s with it := a }
    simp only [Int.natCast_add, Int.natCast_one, Int.cast_ofNat_Int] at sh
    unfold forX whileX; simp only [bind_run, nx, pure_run, sh]
    have := ih n (({ s with it := a } : Dir).up (a + 1)) (by omega) (by unfold Dir.up Dir.move; split <;> rfl)
    unfold forX at this; rw [this, show s.ups (a + 1) = (s.up (a + 1)).ups a from rfl, up_it, ups_it]

/-! ### The whole rollover -/

/-- The files after a rollover: the open one is gone, each other has the next number, and the one with the number `c` is lost. -/
def Dir.roll (s : Dir) (c : Nat) : Dir := { file := fun i => if i = 0 then none else if i ≤ c then s.file (i - 1) else s.file i, opened := false }
/-- No number between two files is free. -/
def Dir.full (s : Dir) : Prop := ∀ i, s.file i = none → s.file (i + 1) = none
theorem ups_file : ∀ (a : Nat) (s : Dir), (∀ i, 1 ≤ i → i ≤ a → s.file i = none → s.file (i + 1) = none) →
    (s.ups a).file = (fun j => if 2 ≤ j ∧ j ≤ a + 1 then s.file (j - 1) else if j = 1 ∧ 1 ≤ a then none else s.file j) ∧ (s.ups a).opened = s.opened := by
  intro a; induction a with
  | zero => intro s _; refine ⟨?_, rfl⟩; funext j; unfold Dir.ups; rw [if_neg (by omega), if_neg (by omega)]
  | succ a ih =>
    intro s H
    have f : (s.up (a + 1)).file = fun x => if x = a + 1 then none else if x = a + 2 then s.file (a + 1) else s.file x := by
      unfold Dir.up Dir.move
      cases h : s.file (a + 1) with
      | some y => simp only [Option.isSome_some, ite_true]
      | none =>
        funext x; simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        have := H (a + 1) (by omega) (by omega) h
        by_cases p : x = a + 1
        · subst p; simp [h]
        · by_cases q : x = a + 2
          · subst q; simp [this]
          · simp [p, q]
    have o : (s.up (a + 1)).opened = s.opened := by unfold Dir.up Dir.move; split <;> rfl
    obtain ⟨u, v⟩ := ih (s.up (a + 1)) (fun i h1 h2 h3 => by
      rw [f] at h3 ⊢; dsimp only at h3 ⊢
      by_cases p : i = a
      · subst p; simp
      · rw [if_neg (by omega), if_neg (by omega)] at h3 ⊢; exact H i h1 (by omega) h3)
    unfold Dir.ups; refine ⟨?_, v.trans o⟩
    rw [u, f]; funext j; dsimp only
    by_cases p : 2 ≤ j ∧ j ≤ a + 1
    · simp only [if_pos p, if_neg (show ¬j - 1 = a + 1 by omega), if_neg (show ¬j - 1 = a + 2 by omega), if_pos (show 2 ≤ j ∧ j ≤ a + 1 + 1 by omega)]
    by_cases q : j = a + 2
    · subst q; simp only [if_neg p, if_neg (show ¬(a + 2 = 1 ∧ 1 ≤ a) by omega), if_neg (show ¬a + 2 = a + 1 by omega), if_true, if_pos (show 2 ≤ a + 2 ∧ a + 2 ≤ a + 1 + 1 by omega)]; rfl
    by_cases r : j = 1
    · subst r
      by_cases t : 1 ≤ a
      · simp [t]
      · obtain rfl : a = 0 := by omega
        simp
    · simp only [if_neg p, if_neg (show ¬(j = 1 ∧ 1 ≤ a) by omega), if_neg (show ¬j = a + 1 by omega), if_neg q, if_neg (show ¬(2 ≤ j ∧ j ≤ a + 1 + 1) by omega), if_neg (show ¬(j = 1 ∧ 1 ≤ a + 1) by omega)]
theorem dir_ext {s t : Dir} (h : s.file = t.file) (h' : s.opened = t.opened) (h'' : s.it = t.it) : s = t := by cases s; cases t; simp_all
theorem backups_run (m c : Nat) (d : Bool) (n : Nat) (s : Dir) (hc : 0 < c) (hn : c ≤ n) (F : s.full) (h0 : (s.file 0).isSome) (hs : s.opened = false) :
    backups (dirW1 m c d) n (.o 0) s = (.ok (), s.roll c) := by
  have a1 (s : Dir) : (dirW1 m c d).attr "backupCount" (.o 0) s = (.ok (.int c), s) := rfl
  have a2 (s : Dir) : (dirW1 m c d).attr "baseFilename" (.o 0) s = (.ok (.file 0), s) := rfl
  have a3 (s : Dir) : (dirW1 m c d).call "_ - _" [.int c, (dirW1 m c d).int 1] s = (.ok (.int ((c : Int) - 1)), s) := rfl
  have a4 (s : Dir) : (dirW1 m c d).call "range(_, _, _)" [.int ((c : Int) - 1), (dirW1 m c d).int 0, (dirW1 m c d).int (-1)] s = (.ok (.rng (c - 1)), s) := by
    show (Except.ok (X.rng ((c : Int) - 1).toNat), s) = _; congr 3; omega
  have a5 (s : Dir) : (dirW1 m c d).call "iter(_)" [.rng (c - 1)] s = (.ok (.o 2), { s with it := c - 1 }) := rfl
  have a6 (s : Dir) : (dirW1 m c d).call "_ + _" [.file 0, (dirW1 m c d).s ".1"] s = (.ok (.file 1), s) := rfl
  have ex (j : Nat) (s : Dir) : asks (dirW1 m c d) "os.path.exists(_)" [.file j] s = (.ok (s.file j).isSome, s) := rfl
  have rm (j : Nat) (s : Dir) : do_ (dirW1 m c d) "os.remove(_)" [.file j] s = (.ok (), s.put j none) := rfl
  have ro (s : Dir) : do_ (dirW1 m c d) "_.rotate(_, _)" [.o 0, .file 0, .file 1] s = (.ok (), if (s.file 0).isSome then s.move 0 1 else s) := by
    have ca (s : Dir) : (dirW m c d).test "callable(_)" [.none] s = (.ok false, s) := rfl
    have at' (s : Dir) : (dirW m c d).attr "rotator" (.o 0) s = (.ok .none, s) := rfl
    have ex (s : Dir) : asks (dirW m c d) "os.path.exists(_)" [.file 0] s = (.ok (s.file 0).isSome, s) := rfl
    have mv (s : Dir) : do_ (dirW m c d) "os.rename(_, _)" [.file 0, .file 1] s = (.ok (), s.move 0 1) := rfl
    show (do let _ ← (do rotate (dirW m c d) (.o 0, .file 0, .file 1); return X.none : M Dir X X) : M Dir X Unit) s = _
    unfold rotate; simp only [bind_run, at', ca, ex, ite_run, mv, pure_run, ite_true]
    cases (s.file 0).isSome <;> rfl
  have L := loop_run m c d (c - 1) n { s with it := c - 1 } (by omega) rfl
  obtain ⟨u, v⟩ := ups_file (c - 1) s (fun i _ _ h => F i h)
  rw [ups_it] at L
  unfold backups over
  simp only [bind_run, a1, a3, a4, a5, L, a2, a6, name_run, ex, ite_run, rm, ro, pure_run]
  generalize hu : s.ups (c - 1) = t at *
  have h0' : (t.file 0).isSome := by rw [u]; dsimp only; rw [if_neg (by omega), if_neg (by omega)]; exact h0
  have fin : ∀ t' : Dir, (t'.file = fun j => if j = 1 then none else t.file j) → t'.opened = false → t'.it = 0 → (if (t'.file 0).isSome then t'.move 0 1 else t') = s.roll c := fun t' e1 e2 e3 => by
    have : (t'.file 0).isSome := by rw [e1]; exact h0'
    rw [if_pos this]; refine dir_ext ?_ e2 e3
    show (fun x => if x = 0 then none else if x = 1 then t'.file 0 else t'.file x) = fun i => if i = 0 then none else if i ≤ c then s.file (i - 1) else s.file i
    funext x; rw [e1, u]; dsimp only
    by_cases p : x = 0
    · rw [if_pos p, if_pos p]
    rw [if_neg p, if_neg p]
    by_cases q : x = 1
    · subst q; rw [if_pos rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [if_neg q, if_neg q]
    by_cases r : x ≤ c
    · rw [if_pos (by omega), if_pos r]
    · rw [if_neg (by omega), if_neg (by omega), if_neg r]
  cases h : t.file 1 with
  | some x =>
    simp only [Option.isSome_some, ite_true]
    refine congrArg (Prod.mk _) (fin (({ t with it := 0 } : Dir).put 1 none) ?_ (v.trans hs) rfl); rfl
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    refine congrArg (Prod.mk _) (fin { t with it := 0 } ?_ (v.trans hs) rfl)
    funext j; show t.file j = _; by_cases p : j = 1
    · subst p; rw [if_pos rfl, h]
    · rw [if_neg p]

/-! ### `emit` -/

/-- One record more, for files that are not empty lists: the first list is the open file. A new file is begun if the size in bytes of the open one is not 0 and comes to `m` or more with the characters of the record; then the oldest of more than `c` backups goes. -/
def emitL (m c : Nat) (l : List (List Rc)) (r : Rc) : List (List Rc) := match l with
  | [] => [[r]]
  | x :: t => if 0 < m ∧ total x ≠ 0 ∧ m ≤ total x + r.chars then [r] :: (x :: t).take c else (x ++ [r]) :: t
theorem emitL_cons (m c : Nat) (x : List Rc) (t : List (List Rc)) (r : Rc) : emitL m c (x :: t) r = if 0 < m ∧ total x ≠ 0 ∧ m ≤ total x + r.chars then [r] :: (x :: t).take c else (x ++ [r]) :: t := rfl
/-- The directory holds these files. -/
def Dir.has (s : Dir) (l : List (List Rc)) : Prop := s.file = fun i => l[i]?
theorem has_full {s : Dir} {l : List (List Rc)} (h : s.has l) : s.full := fun i e => by unfold Dir.has at h; rw [h] at e ⊢; simp only [List.getElem?_eq_none_iff] at e ⊢; omega
theorem rollover_run (m c : Nat) (d : Bool) (n : Nat) (s : Dir) (hc : 0 < c) (hn : c ≤ n) (F : s.full) (h0 : (s.file 0).isSome) (hs : s.opened = true) :
    sizeRollover (dirW1 m c d) n (.o 0) s = (.ok (), if d then s.roll c else { (s.roll c).open_ with opened := true }) := by
  have a1 (s : Dir) : (dirW1 m c d).attr "backupCount" (.o 0) s = (.ok (.int c), s) := rfl
  have a2 (s : Dir) : (dirW1 m c d).test "_ > _" [.int c, (dirW1 m c d).int 0] s = (.ok (decide ((c : Int) > 0)), s) := rfl
  have cl : closeStream (dirW1 m c d) (.o 0) s = (.ok (), { s with opened := false }) := by
    have : (dirW1 m c d).attr "stream" (.o 0) s = (.ok (.o 1), s) := by show (Except.ok (if s.opened then X.o 1 else X.none), s) = _; rw [hs]; rfl
    have tr : (dirW1 m c d).truth (.o 1) s = (.ok true, s) := rfl
    have cc : do_ (dirW1 m c d) "_.close()" [.o 1] s = (.ok (), s) := rfl
    have st : (dirW1 m c d).setattr "stream" (.o 0) (dirW1 m c d).none s = (.ok (), { s with opened := false }) := rfl
    unfold closeStream; simp only [bind_run, this, tr, ite_true, cc, st]
  have op (s : Dir) : openStream (dirW1 m c d) (.o 0) s = (.ok (), if d then s else { s.open_ with opened := true }) := by cases d <;> rfl
  have B := backups_run m c d n { s with opened := false } hc hn F h0 rfl
  unfold sizeRollover; simp only [bind_run, cl, a1, a2, ite_run, B, op]
  rw [if_pos (by simp; omega)]; rfl
theorem exists_run (m c : Nat) (d : Bool) (s : Dir) (h0 : (s.file 0).isSome) : notRegular (dirW1 m c d) (.o 0) s = (.ok false, s) := by
  have a2 (s : Dir) : (dirW1 m c d).attr "baseFilename" (.o 0) s = (.ok (.file 0), s) := rfl
  have ex : asks (dirW1 m c d) "os.path.exists(_)" [.file 0] s = (.ok true, s) := by show (Except.ok (s.file 0).isSome, s) = _; rw [h0]
  have fi : asks (dirW1 m c d) "os.path.isfile(_)" [.file 0] s = (.ok true, s) := by show (Except.ok (s.file 0).isSome, s) = _; rw [h0]
  unfold notRegular Lg.andM; simp only [bind_run, a2, ex, ite_true, fi, pure_run, Bool.not_true]
/-- `shouldRollover` of an open file -/
theorem should_run (m c : Nat) (d : Bool) (s : Dir) (r : Rc) (x : List Rc) (hs : s.opened = true) (h0 : s.file 0 = some x) :
    sizeShould (dirW1 m c d) (.o 0, .rc r) s = (.ok (.bool (decide (0 < m ∧ total x ≠ 0 ∧ m ≤ total x + r.chars))), s) := by
  have st : (dirW1 m c d).attr "stream" (.o 0) s = (.ok (.o 1), s) := by show (Except.ok (if s.opened then X.o 1 else X.none), s) = _; rw [hs]; rfl
  have mx : (dirW1 m c d).attr "maxBytes" (.o 0) s = (.ok (.int m), s) := rfl
  have t1 : (dirW1 m c d).test "_ > _" [.int m, (dirW1 m c d).int 0] s = (.ok (decide ((m : Int) > 0)), s) := rfl
  have nn : (dirW1 m c d).isNone (.o 1) = false := rfl
  have te : (dirW1 m c d).call "_.tell()" [.o 1] s = (.ok (.int (total x)), s) := by show (Except.ok (X.int (total ((s.file 0).getD []))), s) = _; rw [h0]; rfl
  have tr : (dirW1 m c d).truth (.int (total x)) s = (.ok (decide ((total x : Int) ≠ 0)), s) := rfl
  have fo : (dirW1 m c d).call "_.format(_)" [.o 0, .rc r] s = (.ok (.msg r), s) := rfl
  have li : Op.fmt (dirW1 m c d) "%s\n" (.msg r) s = (.ok (.line r), s) := rfl
  have le : (dirW1 m c d).num "len(_)" [.line r] s = (.ok (r.chars : Int), s) := rfl
  have ad : (dirW1 m c d).call "_ + _" [.int (total x), (dirW1 m c d).int r.chars] s = (.ok (.int ((total x : Int) + r.chars)), s) := rfl
  have ge : (dirW1 m c d).test "_ >= _" [.int ((total x : Int) + r.chars), .int m] s = (.ok (decide ((total x : Int) + r.chars ≥ m)), s) := rfl
  have nr := exists_run m c d s (by rw [h0]; rfl)
  unfold sizeShould; simp only [bind_run, st, nn, Bool.false_eq_true, ite_false, pure_run, mx, t1, ite_run]
  by_cases p : 0 < m
  · rw [if_pos (by simp; omega)]
    unfold sizeFull; simp only [bind_run, tryX, st, te, pure_run, tr, ite_run]
    by_cases q : total x = 0
    · rw [if_pos (by simp [q]), decide_eq_false (by simp [q])]; rfl
    · rw [if_neg (by simp [q])]; simp only [fo, li, le, ad, mx, ge, nr, Bool.false_eq_true, ite_false]
      by_cases z : m ≤ total x + r.chars
      · rw [if_pos (by simp; omega), decide_eq_true ⟨p, q, z⟩]; rfl
      · rw [if_neg (by simp; omega), decide_eq_false (by simp [z])]; rfl
  · rw [if_neg (by simp; omega), decide_eq_false (by simp [p])]; rfl
theorem roll_has {s : Dir} {l : List (List Rc)} (c : Nat) (h : s.has l) (hl : l.length ≤ c + 1) : (fun i => if i = 0 then none else (s.roll c).file i) = fun i => if i = 0 then none else (l.take c)[i - 1]? := by
  funext i; unfold Dir.has at h; unfold Dir.roll; dsimp only
  by_cases p : i = 0
  · rw [if_pos p, if_pos p]
  rw [if_neg p, if_neg p, if_neg p, h]; dsimp only
  by_cases q : i ≤ c
  · rw [if_pos q, List.getElem?_take_of_lt (by omega)]
  · rw [if_neg q, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
/-- What `emit` does: the files become those of `emitL`, and nothing is raised. The handler begins with no file (`delay`) or with an open one; it can have at most `c` backups. -/
theorem emit_run (m c : Nat) (d : Bool) (n : Nat) (s : Dir) (l : List (List Rc)) (r : Rc) (hc : 0 < c) (hn : c ≤ n) (h : s.has l) (ho : s.opened = true → l ≠ []) (hl : l.length ≤ c + 1) :
    ∃ s', rotBaseEmit (dirW2 m c d n) (.o 0, .rc r) s = (.ok (), s') ∧ s'.has (emitL m c l r) ∧ s'.opened = true := by
  have em (s : Dir) : do_ (dirW2 m c d n) "logging.FileHandler.emit(_, _)" [.o 0, .rc r] s = (.ok (), { s.put 0 (some ((s.file 0).getD [] ++ [r])) with opened := true }) := rfl
  have key : ∀ (s : Dir) (x : List Rc) (t : List (List Rc)), s.has (x :: t) → s.opened = true → t.length ≤ c →
      asks (dirW2 m c d n) "_.shouldRollover(_)" [.o 0, .rc r] s = (.ok (decide (0 < m ∧ total x ≠ 0 ∧ m ≤ total x + r.chars)), s) →
      ∃ s', rotBaseEmit (dirW2 m c d n) (.o 0, .rc r) s = (.ok (), s') ∧ s'.has (emitL m c (x :: t) r) ∧ s'.opened = true := by
    intro s x t h ho hl hq
    have h0 : s.file 0 = some x := by rw [h]; rfl
    unfold rotBaseEmit tryX
    simp only [bind_run, hq, ite_run]
    by_cases p : 0 < m ∧ total x ≠ 0 ∧ m ≤ total x + r.chars
    · have R := rollover_run m c d n s hc hn (has_full h) (by rw [h0]; rfl) ho
      have D : do_ (dirW2 m c d n) "_.doRollover()" [.o 0] s = (.ok (), if d then s.roll c else { (s.roll c).open_ with opened := true }) := by
        show (do let _ ← (do sizeRollover (dirW1 m c d) n (.o 0); return X.none : M Dir X X) : M Dir X Unit) s = _
        simp only [bind_run, R, pure_run]
      rw [if_pos (decide_eq_true p)]; simp only [D, em]
      refine ⟨_, rfl, ?_, rfl⟩
      rw [emitL_cons, if_pos p]
      have := roll_has c h (by simp; omega)
      funext i; have e := congrFun this i; dsimp only at e ⊢
      by_cases q : i = 0
      · subst q; cases d <;> rfl
      · rw [if_neg q, if_neg q] at e
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [List.getElem?_cons_succ, ← show j + 1 - 1 = j from rfl, ← e]
        cases d <;> rfl
    · rw [if_neg (by simpa using p)]; simp only [pure_run, em]
      refine ⟨_, rfl, ?_, rfl⟩
      rw [emitL_cons, if_neg p]
      funext i; show (if i = 0 then _ else s.file i) = _; rw [h]
      cases i <;> rfl
  by_cases o : s.opened = true
  · obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil (ho o)
    refine key s x t h o (by simpa using hl) ?_
    show (do (dirW2 m c d n).truth (← sizeShould (dirW1 m c d) (.o 0, .rc r)) : M Dir X Bool) s = _
    simp only [bind_run, should_run m c d s r x o (by rw [h]; rfl)]; rfl
  · -- `shouldRollover` opens the file first
    have o' : s.opened = false := by simpa using o
    let s1 : Dir := { s.open_ with opened := true }
    have S : sizeShould (dirW1 m c d) (.o 0, .rc r) s = sizeShould (dirW1 m c d) (.o 0, .rc r) s1 := by
      have st : (dirW1 m c d).attr "stream" (.o 0) s = (.ok .none, s) := by show (Except.ok (if s.opened then X.o 1 else X.none), s) = _; rw [o']; rfl
      have nn : (dirW1 m c d).isNone .none = true := rfl
      have nn' : (dirW1 m c d).isNone (.o 1) = false := rfl
      have op : (dirW1 m c d).call "_._open()" [.o 0] s = (.ok (.o 1), s.open_) := rfl
      have se : (dirW1 m c d).setattr "stream" (.o 0) (.o 1) s.open_ = (.ok (), s1) := rfl
      have st1 : (dirW1 m c d).attr "stream" (.o 0) s1 = (.ok (.o 1), s1) := rfl
      unfold sizeShould; simp only [bind_run, st, nn, ite_true, op, se, st1, nn', Bool.false_eq_true, ite_false, pure_run]
    have E : rotBaseEmit (dirW2 m c d n) (.o 0, .rc r) s = rotBaseEmit (dirW2 m c d n) (.o 0, .rc r) s1 := by
      have : asks (dirW2 m c d n) "_.shouldRollover(_)" [.o 0, .rc r] s = asks (dirW2 m c d n) "_.shouldRollover(_)" [.o 0, .rc r] s1 := by
        show (do (dirW2 m c d n).truth (← sizeShould (dirW1 m c d) (.o 0, .rc r)) : M Dir X Bool) s = (do (dirW2 m c d n).truth (← sizeShould (dirW1 m c d) (.o 0, .rc r)) : M Dir X Bool) s1
        simp only [bind_run, S]
      unfold rotBaseEmit tryX; simp only [bind_run, this]
    rw [E]
    have H : ∀ (x : List Rc) (t : List (List Rc)), s1.has (x :: t) → t.length ≤ c → ∃ s', rotBaseEmit (dirW2 m c d n) (.o 0, .rc r) s1 = (.ok (), s') ∧ s'.has (emitL m c (x :: t) r) ∧ s'.opened = true := fun x t h1 h2 => by
      refine key s1 x t h1 rfl h2 ?_
      show (do (dirW2 m c d n).truth (← sizeShould (dirW1 m c d) (.o 0, .rc r)) : M Dir X Bool) s1 = _
      simp only [bind_run, should_run m c d s1 r x rfl (by rw [h1]; rfl)]; rfl
    cases l with
    | nil =>
      have : s1.has [[]] := by
        funext i; show (if i = 0 then some ((s.file 0).getD []) else s.file i) = _; rw [h]
        cases i with
        | zero => rfl
        | succ i => rfl
      have e : emitL m c [[]] r = emitL m c [] r := by rw [emitL_cons, if_neg (by simp [total])]; rfl
      rw [← e]; exact H [] [] this (by simp)
    | cons x t =>
      have : s1.has (x :: t) := by
        funext i; show (if i = 0 then some ((s.file 0).getD []) else s.file i) = _; rw [h]
        cases i with
        | zero => rfl
        | succ i => rfl
      exact H x t this (by simpa using hl)
end PyLean.TextLibs.Lh
