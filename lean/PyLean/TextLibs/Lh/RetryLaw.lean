import PyLean.TextLibs.Lh.QueueLaw

/-! The waiting times of `SocketHandler.createSocket`, and which files `TimedRotatingFileHandler.getFilesToDelete` names -/

set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lh

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs bind_run pure_run raise_run)

/-! ### createSocket -/

/-- The attributes `sock` (whether there is one), `retryTime` and `retryPeriod`, and how often `makeSocket` was called -/
structure Sock where
  sock : Bool := false
  time : Option Int := none
  period : Int := 0
  tries : Nat := 0
/-- `retryStart`, `retryMax`, `retryFactor`; the time of the call, and whether a connection can be made -/
structure RetryOpts where
  start : Int
  max : Int
  factor : Int
def rtW (P : RetryOpts) (t : Int) (up : Bool) : World Sock X := { empty Sock with
  attr := fun n o => match n, o with
    | "retryTime", .o 0 => fun s => (.ok (match s.time with | some t => .int t | none => .none), s)
    | "retryPeriod", .o 0 => fun s => (.ok (.int s.period), s)
    | "retryStart", .o 0 => pure (.int P.start)
    | "retryMax", .o 0 => pure (.int P.max)
    | "retryFactor", .o 0 => pure (.int P.factor)
    | _, _ => odd
  setattr := fun n o v => match n, o, v with
    | "sock", .o 0, .o 1 => fun s => (.ok (), { s with sock := true })
    | "retryTime", .o 0, .none => fun s => (.ok (), { s with time := none })
    | "retryTime", .o 0, .int t => fun s => (.ok (), { s with time := some t })
    | "retryPeriod", .o 0, .int p => fun s => (.ok (), { s with period := p })
    | _, _, _ => odd
  call := fun n a => match n, a with
    | "time.time()", [] => pure (.int t)
    | "_.makeSocket()", [.o 0] => fun s => (if up then .ok (.o 1) else .error (.exc "OSError"), { s with tries := s.tries + 1 })
    | n, a => ints n a odd }
/-- The calls one after the other, each with its time and whether a connection can be made then -/
def calls (P : RetryOpts) : List (Int × Bool) → M Sock X Unit
  | [] => pure ()
  | (t, up) :: l => do createSocket (rtW P t up) (.o 0); calls P l
/-- The rule, without the attributes: `k` attempts have failed one after the other, and none is made before `next`. The wait after the attempt with the number `k` (from 0) is `min (start * factor ^ k) max`. -/
structure Rule where
  k : Nat := 0
  next : Int := 0
  tries : Nat := 0
  connected : Bool := false
def RetryOpts.wait (P : RetryOpts) (k : Nat) : Int := min (P.start * P.factor ^ k) P.max
def Rule.step (P : RetryOpts) (r : Rule) : Int × Bool → Rule := fun (t, up) =>
  if r.k ≠ 0 ∧ t < r.next then r else if up then { k := 0, next := 0, tries := r.tries + 1, connected := true } else { r with k := r.k + 1, next := t + P.wait r.k, tries := r.tries + 1 }
/-- The attributes say what the rule says. -/
structure Fits (P : RetryOpts) (s : Sock) (r : Rule) : Prop where
  time : s.time = if r.k = 0 then none else some r.next
  period : r.k ≠ 0 → s.period = P.wait (r.k - 1)
  tries : s.tries = r.tries
  sock : s.sock = r.connected
theorem tryX_catch {U O α : Type} {m : M U O α} {g : O → Option (M U O α)} {s s' : U} {e : O} {k : M U O α} (h : m s = (.error e, s')) (hg : g e = some k) : tryX m g s = k s' := by unfold tryX; rw [h]; dsimp only; rw [hg]
theorem wait_succ (P : RetryOpts) (h0 : 0 ≤ P.start) (h1 : P.start ≤ P.max) (h2 : 1 ≤ P.factor) (k : Nat) : min (P.wait k * P.factor) P.max = P.wait (k + 1) := by
  unfold RetryOpts.wait
  have hp : 0 ≤ P.start * P.factor ^ k := Int.mul_nonneg h0 (Int.pow_nonneg (by omega))
  have e : P.start * P.factor ^ (k + 1) = P.start * P.factor ^ k * P.factor := by rw [Int.pow_succ, Int.mul_assoc]
  rw [e]; generalize P.start * P.factor ^ k = a at *
  rcases Int.le_total a P.max with h | h
  · rw [Int.min_eq_left h]
  · rw [Int.min_eq_right h]
    have a1 : P.max * 1 ≤ P.max * P.factor := Int.mul_le_mul_of_nonneg_left h2 (by omega)
    have a2 : P.max * P.factor ≤ a * P.factor := Int.mul_le_mul_of_nonneg_right h (by omega)
    omega
theorem createSocket_run (P : RetryOpts) (h0 : 0 ≤ P.start) (h1 : P.start ≤ P.max) (h2 : 1 ≤ P.factor) (t : Int) (up : Bool) (s : Sock) (r : Rule) (f : Fits P s r) :
    ∃ s', createSocket (rtW P t up) (.o 0) s = (.ok (), s') ∧ Fits P s' (r.step P (t, up)) := by
  have tm (s : Sock) : (rtW P t up).call "time.time()" [] s = (.ok (.int t), s) := rfl
  have rt (s : Sock) : (rtW P t up).attr "retryTime" (.o 0) s = (.ok (match s.time with | some t => .int t | none => .none), s) := rfl
  have rp (s : Sock) : (rtW P t up).attr "retryPeriod" (.o 0) s = (.ok (.int s.period), s) := rfl
  have rs (s : Sock) : (rtW P t up).attr "retryStart" (.o 0) s = (.ok (.int P.start), s) := rfl
  have rm (s : Sock) : (rtW P t up).attr "retryMax" (.o 0) s = (.ok (.int P.max), s) := rfl
  have rf (s : Sock) : (rtW P t up).attr "retryFactor" (.o 0) s = (.ok (.int P.factor), s) := rfl
  have w1 (s : Sock) : (rtW P t up).setattr "sock" (.o 0) (.o 1) s = (.ok (), { s with sock := true }) := rfl
  have w2 (s : Sock) : (rtW P t up).setattr "retryTime" (.o 0) (rtW P t up).none s = (.ok (), { s with time := none }) := rfl
  have w3 (p : Int) (s : Sock) : (rtW P t up).setattr "retryTime" (.o 0) (.int p) s = (.ok (), { s with time := some p }) := rfl
  have w4 (p : Int) (s : Sock) : (rtW P t up).setattr "retryPeriod" (.o 0) (.int p) s = (.ok (), { s with period := p }) := rfl
  have ge (a b : Int) (s : Sock) : (rtW P t up).test "_ >= _" [.int a, .int b] s = (.ok (decide (a ≥ b)), s) := rfl
  have gt (a b : Int) (s : Sock) : (rtW P t up).test "_ > _" [.int a, .int b] s = (.ok (decide (a > b)), s) := rfl
  have mu (a b : Int) (s : Sock) : (rtW P t up).call "_ * _" [.int a, .int b] s = (.ok (.int (a * b)), s) := rfl
  have ad (a b : Int) (s : Sock) : (rtW P t up).call "_ + _" [.int a, .int b] s = (.ok (.int (a + b)), s) := rfl
  have ma (s : Sock) : (rtW P t up).call "_.makeSocket()" [.o 0] s = (if up then .ok (.o 1) else .error (.exc "OSError"), { s with tries := s.tries + 1 }) := rfl
  have n1 : (rtW P t up).isNone .none = true := rfl
  have n2 (i : Int) : (rtW P t up).isNone (.int i) = false := rfl
  have os : (rtW P t up).isExc "OSError" (.exc "OSError") = true := rfl
  have bo0 (s : Sock) (h : s.time = none) : backOff (rtW P t up) (.o 0) (.int t) s = (.ok (), { s with period := P.start, time := some (t + P.start) }) := by
    unfold backOff; simp only [bind_run, rt, h, n1, ite_true, rs, w4, rp, ad, w3]
  have bo1 (s : Sock) (x : Int) (h : s.time = some x) : backOff (rtW P t up) (.o 0) (.int t) s = (.ok (), { s with period := min (s.period * P.factor) P.max, time := some (t + min (s.period * P.factor) P.max) }) := by
    unfold backOff; simp only [bind_run, rt, h, n2, Bool.false_eq_true, ite_false, rp, rf, mu, w4, rm, gt, ite_run, pure_run, decide_eq_true_eq]
    split
    · rename_i q; rw [Int.min_eq_right (by omega)]; simp only [rm, rp, ad, w3]
    · rename_i q; rw [Int.min_eq_left (by omega)]; simp only [rp, ad, w3]
  have att (s : Sock) : tryX (do (rtW P t up).setattr "sock" (.o 0) (← (rtW P t up).call "_.makeSocket()" [.o 0]); (rtW P t up).setattr "retryTime" (.o 0) (rtW P t up).none) (on (rtW P t up) "OSError" fun _ => backOff (rtW P t up) (.o 0) (.int t)) s =
      if up then (.ok (), { s with sock := true, time := none, tries := s.tries + 1 }) else backOff (rtW P t up) (.o 0) (.int t) { s with tries := s.tries + 1 } := by
    cases hu : up
    · subst hu; rw [if_neg (by decide)]
      refine tryX_catch (e := X.exc "OSError") (s' := { s with tries := s.tries + 1 }) (k := backOff (rtW P t false) (.o 0) (.int t)) ?_ ?_
      · simp only [bind_run, ma, Bool.false_eq_true, ite_false]
      · exact if_pos os
    · subst hu; refine tryX_ok ?_; simp only [bind_run, ma, ite_true, w1, w2]
  obtain ⟨sk, ti, pe, tr⟩ := s
  obtain ⟨f1, f2, f3, f4⟩ := f
  dsimp only at f1 f2 f3 f4
  subst f1 f3 f4
  unfold createSocket Rule.step
  by_cases k0 : r.k = 0
  · simp only [k0, ite_true, bind_run, tm, rt, n1, pure_run, att, ne_eq, not_true_eq_false, false_and, ite_false]
    cases up
    · simp only [Bool.false_eq_true, ite_false]; rw [bo0 _ rfl]
      refine ⟨_, rfl, ?_⟩; exact ⟨by simp [RetryOpts.wait, Int.min_eq_left h1], fun _ => by simp [RetryOpts.wait, Int.min_eq_left h1], rfl, rfl⟩
    · simp only [ite_true]
      refine ⟨_, rfl, ?_⟩; exact ⟨rfl, fun h => absurd rfl h, rfl, rfl⟩
  · by_cases e : t < r.next
    · simp only [k0, ite_false, bind_run, tm, rt, n2, Bool.false_eq_true, ge, show ¬(t ≥ r.next) by omega, decide_false, pure_run, ne_eq, not_false_eq_true, e, true_and, ite_true]
      refine ⟨_, rfl, ?_⟩; exact ⟨by simp [k0], f2, rfl, rfl⟩
    · have p := f2 k0
      obtain ⟨j, hj⟩ : ∃ j, r.k = j + 1 := ⟨r.k - 1, by omega⟩
      rw [hj] at p; simp only [Nat.add_sub_cancel] at p
      have ws := wait_succ P h0 h1 h2 j
      simp only [k0, ite_false, bind_run, tm, rt, n2, Bool.false_eq_true, ge, show t ≥ r.next by omega, decide_true, ite_true, pure_run, att, ne_eq, not_false_eq_true, e, and_false]
      cases up
      · simp only [Bool.false_eq_true, ite_false]; rw [bo1 _ r.next rfl]
        dsimp only; rw [p, ws]
        refine ⟨_, rfl, ?_⟩; exact ⟨by simp [hj], fun _ => by simp [hj], rfl, rfl⟩
      · simp only [ite_true]
        refine ⟨_, rfl, ?_⟩; exact ⟨rfl, fun h => absurd rfl h, rfl, rfl⟩
/-- For any calls of `createSocket`, at any times, with a connection that can be made or not: an attempt is made at the first call, and after an attempt that failed not before its wait is over; the wait after the failure number `k` in a row (from 0) is `retryStart * retryFactor ** k`, at most `retryMax`; a success begins again
at 0. Preconditions: `0 <= retryStart <= retryMax` and `retryFactor >= 1`, as the class sets them. -/
def RetryLaw : Prop := ∀ (P : RetryOpts) (l : List (Int × Bool)), 0 ≤ P.start → P.start ≤ P.max → 1 ≤ P.factor → ∃ s, calls P l {} = (.ok (), s) ∧ Fits P s (l.foldl (Rule.step P) {})
theorem calls_run (P : RetryOpts) (h0 : 0 ≤ P.start) (h1 : P.start ≤ P.max) (h2 : 1 ≤ P.factor) : ∀ (l : List (Int × Bool)) (s : Sock) (r : Rule), Fits P s r → ∃ s', calls P l s = (.ok (), s') ∧ Fits P s' (l.foldl (Rule.step P) r)
  | [], s, r, f => ⟨s, rfl, f⟩
  | (t, up) :: l, s, r, f => by
    obtain ⟨s1, e1, f1⟩ := createSocket_run P h0 h1 h2 t up s r f
    obtain ⟨s2, e2, f2⟩ := calls_run P h0 h1 h2 l s1 _ f1
    exact ⟨s2, by unfold calls; rw [bind_run, e1]; exact e2, f2⟩
theorem retryLaw_proven : RetryLaw := fun P l h0 h1 h2 => calls_run P h0 h1 h2 l {} {} ⟨rfl, fun h => absurd rfl h, rfl, rfl⟩

/-! ### getFilesToDelete -/

/-- The names in the directory, the name of the log file, `backupCount`, the pattern for the end of a name, and the order of the names -/
structure DelOpts where
  names : List T
  base : T
  count : Int
  pat : T → Bool
  le : T → T → Bool
def pathOf : X → T | .path t => t | _ => []
def delW (P : DelOpts) : World (List T) X := { empty (List T) with
  attr := fun n o => match n, o with
    | "baseFilename", .o 0 => pure (.o 1)
    | "namer", .o 0 => pure .none
    | "extMatch", .o 0 => pure (.o 2)
    | "backupCount", .o 0 => pure (.int P.count)
    | _, _ => odd
  num := fun n a => match n, a with
    | "len(_)", [.str t] => pure t.length
    | "len(_)", [.lst l] => pure l.length
    | _, _ => odd
  call := fun n a => match n, a with
    | "os.path.split(_)", [.o 1] => pure (.pair (.o 3) (.str P.base))
    | "os.listdir(_)", [.o 3] => pure (.o 4)
    | "iter(_)", [.o 4] => fun _ => (.ok (.o 5), P.names)
    | "_ + _", [.str a, .str b] => pure (.str (a ++ b))
    | "_[:_]", [.str t, .int i] => pure (.str (t.take i.toNat))
    | "_[_:]", [.str t, .int i] => pure (.str (t.drop i.toNat))
    | "_[:_]", [.lst l, .int i] => pure (.lst (if 0 ≤ i then l.take i.toNat else l.take (l.length - (-i).toNat)))
    | "_[_:]", [.lst l, .int i] => pure (.lst (l.drop i.toNat))
    | "_.fullmatch(_)", [.o 2, .str t] => pure (.bool (P.pat t))
    | "os.path.join(_, _)", [.o 3, .str t] => pure (.path t)
    | "_.sort()", [.lst l] => pure (.lst (l.mergeSort fun a b => P.le (pathOf a) (pathOf b)))
    | n, a => ints n a odd
  next := fun o => match o with
    | .o 5 => fun s => match s with | [] => (.ok none, s) | t :: l => (.ok (some (.str t)), l)
    | _ => odd }
/-- The name is that of the log file, a dot, and an end that the pattern takes. -/
def DelOpts.own (P : DelOpts) (t : T) : Bool := (P.base ++ [46]).isPrefixOf t && P.pat (t.drop (P.base.length + 1))
theorem delLoop_run (P : DelOpts) : ∀ (l : List T) (n : Nat) (s : List T) (r : List X), l.length < n → s = l →
    forX (delW P) (fun r f => do
      if (← (delW P).test "_ == _" [← (delW P).call "_[:_]" [f, (delW P).int ((P.base ++ [46]).length : Int)], .str (P.base ++ [46])]) = true then
        let suffix ← (delW P).call "_[_:]" [f, (delW P).int ((P.base ++ [46]).length : Int)]
        if (← asks (delW P) "_.fullmatch(_)" [← (delW P).attr "extMatch" (.o 0), suffix]) = true then return r ++ [← (delW P).call "os.path.join(_, _)" [.o 3, f]] else return r
      else return r) (.o 5) n r s = (.ok (r ++ (l.filter P.own).map .path), [])
  | [], n, s, r, h, e => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
    subst e
    have nx : (delW P).next (.o 5) [] = (.ok none, []) := rfl
    unfold forX whileX; simp only [bind_run, nx, pure_run]; simp
  | t :: l, n, s, r, h, e => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
    subst e
    have nx : (delW P).next (.o 5) (t :: l) = (.ok (some (.str t)), l) := rfl
    have ta (s : List T) : (delW P).call "_[:_]" [.str t, (delW P).int ((P.base ++ [46]).length : Int)] s = (.ok (.str (t.take (P.base ++ [46]).length)), s) := rfl
    have dr (s : List T) : (delW P).call "_[_:]" [.str t, (delW P).int ((P.base ++ [46]).length : Int)] s = (.ok (.str (t.drop (P.base ++ [46]).length)), s) := rfl
    have eq (a b : T) (s : List T) : (delW P).test "_ == _" [.str a, .str b] s = (.ok (decide (a = b)), s) := rfl
    have ex (s : List T) : (delW P).attr "extMatch" (.o 0) s = (.ok (.o 2), s) := rfl
    have fm (a : T) (s : List T) : asks (delW P) "_.fullmatch(_)" [.o 2, .str a] s = (.ok (P.pat a), s) := rfl
    have jo (s : List T) : (delW P).call "os.path.join(_, _)" [.o 3, .str t] s = (.ok (.path t), s) := rfl
    have ih (r) := delLoop_run P l n l r (by simp at h; omega) rfl
    unfold forX at ih ⊢; unfold whileX
    simp only [bind_run, ite_run, pure_run] at ih
    simp only [bind_run, nx, ta, eq, ite_run, dr, ex, fm, jo, pure_run]
    have pf : (P.base ++ [46]).isPrefixOf t = decide (t.take (P.base ++ [46]).length = P.base ++ [46]) := by
      rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, decide_eq_true_iff, List.prefix_iff_eq_take]; exact eq_comm
    have le : (P.base ++ [46]).length = P.base.length + 1 := by simp
    by_cases a : t.take (P.base ++ [46]).length = P.base ++ [46]
    · have hb : P.pat (t.drop (P.base ++ [46]).length) = P.pat (t.drop (P.base.length + 1)) := by rw [le]
      cases b : P.pat (t.drop (P.base.length + 1))
      · have ow : P.own t = false := by unfold DelOpts.own; rw [pf, b, Bool.and_false]
        simp only [a, hb, b, decide_true, ite_true, Bool.false_eq_true, ite_false]
        rw [ih, List.filter_cons, ow]; simp
      · have ow : P.own t = true := by unfold DelOpts.own; rw [pf, b, decide_eq_true a]; rfl
        simp only [a, hb, b, decide_true, ite_true]
        rw [ih, List.filter_cons, ow]; simp
    · have ow : P.own t = false := by unfold DelOpts.own; rw [pf, decide_eq_false a, Bool.false_and]
      simp only [a, decide_false, Bool.false_eq_true, ite_false]
      rw [ih, List.filter_cons, ow]; simp
/-- For any names in the directory (each once), any `backupCount` of 0 or more, any pattern and any total order of the names: the files to delete together with some others are exactly the files whose name is that of the log, a dot and an end that the pattern takes, each once; each file to delete comes before each of the others in the order;
and of the others there are `backupCount`, or all if there are fewer. So nothing else is ever deleted. With an end like `2026-12-27` the order of the names is that of the dates. -/
def DeleteLaw : Prop := ∀ (P : DelOpts) (n : Nat), (∀ a b c, P.le a b = true → P.le b c = true → P.le a c = true) → (∀ a b, (P.le a b || P.le b a) = true) → 0 ≤ P.count → P.names.length < n → ∃ (del keep : List T) (s : List T),
  filesToDelete (delW P) n (.o 0) [] = (.ok (.lst (del.map .path)), s) ∧ (del ++ keep).Perm (P.names.filter P.own) ∧ (∀ a ∈ del, ∀ b ∈ keep, P.le a b = true) ∧ keep.length = min P.count.toNat (P.names.filter P.own).length
theorem deleteLaw_proven : DeleteLaw := fun P n tr to hc hn => by
  have b1 (s : List T) : (delW P).attr "baseFilename" (.o 0) s = (.ok (.o 1), s) := rfl
  have b2 (s : List T) : (delW P).call "os.path.split(_)" [.o 1] s = (.ok (.pair (.o 3) (.str P.base)), s) := rfl
  have b3 (s : List T) : (delW P).pair (.pair (.o 3) (.str P.base)) s = (.ok (.o 3, .str P.base), s) := rfl
  have b4 (s : List T) : (delW P).call "os.listdir(_)" [.o 3] s = (.ok (.o 4), s) := rfl
  have b5 (s : List T) : (delW P).attr "namer" (.o 0) s = (.ok .none, s) := rfl
  have b6 : (delW P).isNone .none = true := rfl
  have b7 (s : List T) : (delW P).call "_ + _" [.str P.base, (delW P).s "."] s = (.ok (.str (P.base ++ [46])), s) := rfl
  have b8 (s : List T) : (delW P).num "len(_)" [.str (P.base ++ [46])] s = (.ok ((P.base ++ [46]).length : Int), s) := rfl
  have b9 (s : List T) : (delW P).call "iter(_)" [.o 4] s = (.ok (.o 5), P.names) := rfl
  have c1 (s : List T) : (delW P).attr "backupCount" (.o 0) s = (.ok (.int P.count), s) := rfl
  have c2 (k : Nat) (s : List T) : (delW P).test "_ < _" [(delW P).int k, .int P.count] s = (.ok (decide ((k : Int) < P.count)), s) := rfl
  have c3 (l : List X) (s : List T) : (delW P).call "_.sort()" [(delW P).lst l] s = (.ok (.lst (l.mergeSort fun a b => P.le (pathOf a) (pathOf b))), s) := rfl
  have c4 (l : List X) (s : List T) : (delW P).num "len(_)" [.lst l] s = (.ok (l.length : Int), s) := rfl
  have c5 (a b : Int) (s : List T) : (delW P).call "_ - _" [(delW P).int a, .int b] s = (.ok (.int (a - b)), s) := rfl
  have c6 (l : List X) (i : Int) (s : List T) : (delW P).call "_[:_]" [.lst l, .int i] s = (.ok (.lst (if 0 ≤ i then l.take i.toNat else l.take (l.length - (-i).toNat))), s) := rfl
  have L := delLoop_run P P.names n P.names [] hn rfl
  generalize hF : P.names.filter P.own = F at *
  have R : ∀ s, matchPlain (delW P) n (.o 0) (.o 3) (.str P.base) (.o 4) s = (.ok (F.map .path), []) := fun s => by
    unfold matchPlain over; rw [bind_run, b7]; dsimp only; rw [bind_run, b8]; dsimp only; rw [bind_run, b9]; dsimp only; exact L
  have so : (F.map X.path).mergeSort (fun a b => P.le (pathOf a) (pathOf b)) = (F.mergeSort P.le).map .path := (List.map_mergeSort (r := P.le) (s := fun a b => P.le (pathOf a) (pathOf b)) (f := X.path) (l := F) (fun _ _ _ _ => rfl)).symm
  have pe := List.mergeSort_perm F P.le
  have pw := List.pairwise_mergeSort (le := P.le) tr to F
  have le := pe.length_eq
  unfold filesToDelete
  simp only [bind_run, b1, b2, b3, b4, b5, b6, ite_true, R, c1, c2, ite_run, List.length_map]
  by_cases a : (F.length : Int) < P.count
  · refine ⟨[], F.mergeSort P.le, [], ?_, by simpa using pe, by simp, by rw [le]; omega⟩
    simp only [a, decide_true, ite_true, pure_run]; rfl
  · refine ⟨(F.mergeSort P.le).take (F.length - P.count.toNat), (F.mergeSort P.le).drop (F.length - P.count.toNat), [], ?_, by rw [List.take_append_drop]; exact pe, ?_, by rw [List.length_drop, le]; omega⟩
    · simp only [a, decide_false, Bool.false_eq_true, ite_false, c3, so, c4, c1, c5, c6, List.length_map, le]
      rw [if_pos (by omega), show ((F.length : Int) - P.count).toNat = F.length - P.count.toNat by omega, List.map_take]
    · intro x hx y hy
      rw [← List.take_append_drop (F.length - P.count.toNat) (F.mergeSort P.le)] at pw
      exact (List.pairwise_append.1 pw).2.2 x hx y hy
end PyLean.TextLibs.Lh
