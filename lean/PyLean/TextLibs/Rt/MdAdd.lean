import PyLean.TextLibs.Mb.MaildirLaw

/-! `Maildir.add` (Lib/mailbox.py:299-339) on an actual tree of files -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Rt.Mda

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Mb PyLean.TextLibs.Mb.Md PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T M)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Mb.Law (bind_of low_of self_run set_run ret_run ite_run catch_ok)
open PyLean.Binary64 (F64)

/-! ### Files -/

/-- A file: its bytes, and the times of the last access and the last change -/
structure Fil where
  data : B
  atime : F64
  mtime : F64
deriving DecidableEq
/-- The files by their paths -/
abbrev Dk := T → Option Fil
def upd (u : Dk) (p : T) (x : Option Fil) : Dk := fun q => if q = p then x else u q
def noFile : PyExc := .named "FileNotFoundError" "[Errno 2] No such file or directory"
def isFile : PyExc := .named "FileExistsError" "[Errno 17] File exists"
/-- The clock, which stands still during a call, the host, the process, and the bytes that BytesGenerator writes for a message by its number -/
structure Env where
  now : F64
  host : T
  pid : Int
  flat : Nat → B
/-- The operations of `os` and of files that `add` takes; `W` has the others. An open file is its path. A line feed is the end of a line, as on Unix. -/
def dW (E : Env) (W : MdW Dk T) : MdW Dk T := { W with
  now := pure E.now
  host := pure E.host
  pid := pure E.pid
  hasFsync := true
  linesep := [10]
  nameOf := id
  isA := fun n e => n = e.className || (n = "OSError" && (e.className = "FileNotFoundError" || e.className = "FileExistsError"))
  errno := fun n e => n = "EEXIST" && e.className = "FileExistsError"
  look := fun p u => if (u p).isSome = true then (.ok (), u) else (.error noFile, u)
  read := fun p _ u => match u p with | some x => (.ok x.data, u) | none => (.error noFile, u)
  openF := fun p m u => if m = cs "rb" then (if (u p).isSome = true then (.ok p, u) else (.error noFile, u)) else if (u p).isSome = true then (.error isFile, u) else (.ok p, upd u p (some ⟨[], E.now, E.now⟩))
  write := fun p b u => match u p with | some x => (.ok (), upd u p (some ⟨x.data ++ b, x.atime, E.now⟩)) | none => (.error noFile, u)
  flush := fun _ => pure ()
  fileno := fun _ => pure 3
  fsync := fun _ => pure ()
  close := fun _ => pure ()
  link := fun a b u => match u a with | some x => if (u b).isSome = true then (.error isFile, u) else (.ok (), upd u b (some x)) | none => (.error noFile, u)
  rename := fun a b u => match u a with | some x => (.ok (), upd (upd u a none) b (some x)) | none => (.error noFile, u)
  remove := fun p u => if (u p).isSome = true then (.ok (), upd u p none) else (.error noFile, u)
  atime := fun p u => match u p with | some x => (.ok x.atime, u) | none => (.error noFile, u)
  utime := fun p a m u => match u p with | some x => (.ok (), upd u p (some ⟨x.data, a, m⟩)) | none => (.error noFile, u)
  box := { W.box with flatten := fun i _ => pure (E.flat i) } }

/-! ### What `add` does -/

/-- The path of a name in a directory of the mailbox -/
def inDir (path : T) (d : String) (name : T) : T := (if path.getLast? = some 47 then path else path ++ [47]) ++ cs d ++ 47 :: name
/-- The key: seconds, microseconds, process, number and host, where a slash and a colon of the host are written as \057 and \072 -/
def keyOf (E : Env) (count : Int) : T :=
  Zf.dec E.now.truncInt ++ cs ".M" ++ Zf.dec (F64.mul (mod1 E.now) (fl 1000000)).truncInt ++ cs "P" ++ Zf.dec E.pid ++ cs "Q" ++ Zf.dec count ++ [46] ++ E.host.flatMap fun c => if c = 47 then cs "\\057" else if c = 58 then cs "\\072" else [c]
/-- A message, what is written for it, its directory, info and date -/
inductive Msg (E : Env) : MIn → B → String → T → F64 → Prop
  | bytes (b) : Msg E ⟨.bytes b, none⟩ b "new" [] E.now
  | email (m) : Msg E ⟨.email m, none⟩ (E.flat m.id) "new" [] E.now
  | maildir (m d i t) : d = "new" ∨ d = "cur" → Msg E ⟨.email m, some (cs d, i, t)⟩ (E.flat m.id) d i t
abbrev AddFn := MdW Dk T → Nat → MIn → DM Dk T
/-- With the key `k` and the name `k` or `k:info`: if tmp has a file `k`, or the directory of the message has the name, an ExternalClashError, and all files are as before. Else the result is `k`, and there is one file more, with that name, the bytes of the message and its date; every other file is as before, and none is left in tmp. The key has no slash and no colon. The counter goes up by one if tmp had no such file. -/
def AddLaw (f : AddFn) : Prop := ∀ (E : Env) (W : MdW Dk T) (n : Nat) (m : MIn) (b : B) (d : String) (i : T) (t : F64) (s : Mdir) (u : Dk), Msg E m b d i t → s.path ≠ [] → s.colon = 58 →
  let k := keyOf E s.count
  let tmp := inDir s.path "tmp" k
  let dest := inDir s.path d (if i = [] then k else k ++ 58 :: i)
  let r := f (dW E W) n m (s, u)
  47 ∉ k ∧ 58 ∉ k ∧
  (u tmp ≠ none → r = (.error (clashE (cs "Name clash prevented file creation: " ++ tmp)), s, u)) ∧
  (u tmp = none → u dest ≠ none → r = (.error (clashE (cs "Name clash with existing message: " ++ dest)), { s with count := s.count + 1 }, u)) ∧
  (u tmp = none → u dest = none → r = (.ok k, { s with count := s.count + 1 }, upd u dest (some ⟨b, E.now, t⟩)))
def AddReal : Prop := AddLaw fun W n m => Md.add W n m

/-! ### Names -/

theorem dec_ok3 (n : Int) : ∀ c ∈ Zf.dec n, c ≠ 46 ∧ c ≠ 47 ∧ c ≠ 58 := by
  have hn : ∀ k : Nat, ∀ c ∈ (toString k).toList.map Char.toNat, c ≠ 46 ∧ c ≠ 47 ∧ c ≠ 58 := by
    intro k c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    have : x.isDigit = true := Nat.isDigit_of_mem_toDigits (b := 10) (n := k) (by omega) (by omega) (by simpa [Nat.repr] using hx)
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
    have h1 : 48 ≤ x.toNat := this.1
    have h2 : x.toNat ≤ 57 := this.2
    omega
  intro c hc
  cases n with
  | ofNat k => exact hn k c hc
  | negSucc k =>
    have : Zf.dec (Int.negSucc k) = 45 :: (toString (k + 1)).toList.map Char.toNat := by
      show ((("-" : String) ++ toString (k + 1)).toList.map Char.toNat) = _
      rw [String.toList_append]; rfl
    rw [this] at hc
    rcases List.mem_cons.1 hc with rfl | hc
    · omega
    · exact hn _ c hc
theorem dec_ok (n : Int) : ∀ c ∈ Zf.dec n, c ≠ 47 ∧ c ≠ 58 := fun c h => (dec_ok3 n c h).2
theorem dec_ne (n : Int) : Zf.dec n ≠ [] := by
  have g : ∀ k : Nat, (toString k).toList ≠ [] := fun k => by simp [Nat.repr]
  cases n with
  | ofNat k => intro h; exact g k (List.map_eq_nil_iff.1 h)
  | negSucc k =>
    intro h
    have h : ((("-" : String) ++ toString (k + 1)).toList.map Char.toNat) = [] := h
    rw [String.toList_append] at h; simp at h
theorem host_eq (h : T) : hostName h = h.flatMap fun c => if c = 47 then cs "\\057" else if c = 58 then cs "\\072" else [c] := by
  unfold hostName; rw [List.flatMap_assoc]; congr 1; funext c
  by_cases h1 : c = 47
  · subst h1; decide
  · by_cases h2 : c = 58
    · subst h2; decide
    · simp [h1, h2]
theorem key_eq (E : Env) (c : Int) : uniqOf E.now E.pid c E.host = keyOf E c := by unfold uniqOf keyOf; rw [host_eq]; rfl
theorem key_ok (E : Env) (c : Int) : ∀ x ∈ keyOf E c, x ≠ 47 ∧ x ≠ 58 := by
  intro x hx
  unfold keyOf at hx
  simp only [List.mem_append, List.mem_flatMap] at hx
  rcases hx with (((((((h | h) | h) | h) | h) | h) | h) | h) | ⟨y, _, h⟩
  · exact dec_ok _ x h
  · revert h; revert x; decide
  · exact dec_ok _ x h
  · revert h; revert x; decide
  · exact dec_ok _ x h
  · revert h; revert x; decide
  · exact dec_ok _ x h
  · revert h; revert x; decide
  · split at h
    · revert h; revert x; decide
    · split at h
      · revert h; revert x; decide
      · simp at h; subst h; constructor <;> assumption
theorem key_ne (E : Env) (c : Int) : keyOf E c ≠ [] := by unfold keyOf; simp
theorem pj_in (p : T) (hp : p ≠ []) (d : String) (hd : (cs d).head? ≠ some 47) (h1 : cs d ≠ []) (h2 : (cs d).getLast? ≠ some 47) (x : T) (hx : x.head? ≠ some 47) : pj (pj p (cs d)) x = inDir p d x := by
  have a : pj p (cs d) = (if p.getLast? = some 47 then p else p ++ [47]) ++ cs d := by
    unfold pj; rw [if_neg hd]; by_cases h : p.getLast? = some 47 <;> simp [h, hp]
  rw [a]; unfold inDir
  generalize (if p.getLast? = some 47 then p else p ++ [47]) = q
  have b : (q ++ cs d).getLast? ≠ some 47 := by
    rw [List.getLast?_append]; cases e : (cs d).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 e) h1
    | some z => rw [e] at h2; simpa using h2
  unfold pj; rw [if_neg hx, if_neg (by rintro (h | h); exact h1 (List.append_eq_nil_iff.1 h).2; exact b h)]
theorem tail_in (p : T) (d : String) (k : T) (h : ∀ x ∈ k, x ≠ 47) : (psplit (inDir p d k)).2 = k := by
  unfold psplit inDir; dsimp only
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.takeWhile_append_of_pos (by simpa using h)]
  simp
theorem key_first (E : Env) (c : Int) : first 58 (keyOf E c) = keyOf E c := by
  rw [first_stem]; exact tw_self fun a h => by simpa using (key_ok E c a h).2
theorem dir_ne {p : T} {d : String} {x y : T} (h : d = "new" ∨ d = "cur") : inDir p "tmp" x ≠ inDir p d y := by
  unfold inDir; generalize (if p.getLast? = some 47 then p else p ++ [47]) = q
  intro e; rw [List.append_assoc, List.append_assoc] at e
  have e := List.append_cancel_left e
  rcases h with rfl | rfl <;> (injection e with e; exact absurd e (by decide))

/-! ### The run -/

variable {E : Env} {W : MdW Dk T}
theorem same_upd (u : Dk) (p : T) (h : u p = none) : upd u p none = u := by
  funext q; unfold upd; split
  · next e => rw [e, h]
  · rfl
theorem upd_at (u : Dk) (p : T) (x : Option Fil) : upd u p x p = x := by simp [upd]
theorem upd_upd (u : Dk) (p : T) (x y : Option Fil) : upd (upd u p x) p y = upd u p y := by funext q; unfold upd; split <;> rfl
theorem nl_same (b : B) : nl [10] b = b := by unfold nl; induction b with | nil => rfl | cons c r ih => rw [List.flatMap_cons, ih]; by_cases h : c = 10 <;> simp [h]
theorem dump_run {m : MIn} {b : B} {d : String} {i : T} {t : F64} (hm : Msg E m b d i t) (n : Nat) (p : T) (u : Dk) : dumpTo (dW E W).toSfW p false n m.msg false (upd u p (some ⟨[], E.now, E.now⟩)) = (.ok (), upd u p (some ⟨b, E.now, E.now⟩)) := by
  have w : ∀ b : B, (dW E W).write p b (upd u p (some ⟨[], E.now, E.now⟩)) = (.ok (), upd u p (some ⟨b, E.now, E.now⟩)) := by
    intro b
    show (match upd u p (some ⟨[], E.now, E.now⟩) p with | some x => (.ok (), upd (upd u p (some ⟨[], E.now, E.now⟩)) p (some ⟨x.data ++ b, x.atime, E.now⟩)) | none => (.error noFile, _) : Py Unit × Dk) = _
    rw [upd_at]; dsimp only; rw [upd_upd]; rfl
  have g : ∀ b : B, whole { (dW E W).box with write := (dW E W).write p, linesep := [10], append := false } (nl [10] b) (upd u p (some ⟨[], E.now, E.now⟩)) = (.ok (), upd u p (some ⟨b, E.now, E.now⟩)) := by
    intro b; unfold whole; rw [nl_same]
    exact (bind_of (w b)).trans rfl
  cases hm with
  | bytes b => exact g b
  | email m => exact (bind_of (a := E.flat m.id) rfl).trans (g _)
  | maildir m => exact (bind_of (a := E.flat m.id) rfl).trans (g _)
theorem create_run (s : Mdir) (u : Dk) (hp : s.path ≠ []) : createTmp (dW E W) (s, u) =
    if (u (inDir s.path "tmp" (keyOf E s.count))).isSome = true then (.error (clashE (cs "Name clash prevented file creation: " ++ inDir s.path "tmp" (keyOf E s.count))), s, u)
    else (.ok (inDir s.path "tmp" (keyOf E s.count)), { s with count := s.count + 1 }, upd u (inDir s.path "tmp" (keyOf E s.count)) (some ⟨[], E.now, E.now⟩)) := by
  unfold createTmp
  refine (bind_of (a := E.now) (s' := (s, u)) rfl).trans ((bind_of (a := E.host) (s' := (s, u)) rfl).trans ((bind_of (a := E.pid) (s' := (s, u)) rfl).trans ((bind_of (self_run _)).trans ?_)))
  dsimp only
  have hk : (keyOf E s.count).head? ≠ some 47 := by
    intro h; exact (key_ok E s.count 47 (List.mem_of_mem_head? h)).1 rfl
  rw [key_eq, pj_in s.path hp "tmp" (by decide) (by decide) (by decide) _ hk]
  generalize inDir s.path "tmp" (keyOf E s.count) = p
  have l : (dW E W).look p u = if (u p).isSome = true then (.ok (), u) else (.error noFile, u) := rfl
  by_cases h : (u p).isSome = true
  · rw [if_pos h]
    rw [if_pos h] at l
    refine (bind_of (a := none) (s' := (s, u)) (catch_ok ((bind_of (low_of l)).trans rfl))).trans rfl
  · rw [if_neg h]
    rw [if_neg h] at l
    have o : createCarefully (dW E W).toLkW p u = (.ok p, upd u p (some ⟨[], E.now, E.now⟩)) := by
      show (if cs "xb+" = cs "rb" then (if (u p).isSome = true then (.ok p, u) else (.error noFile, u)) else if (u p).isSome = true then (.error isFile, u) else (.ok p, upd u p (some ⟨[], E.now, E.now⟩)) : Py T × Dk) = _; rw [if_neg (by decide), if_neg h]
    refine (bind_of (a := some p) (s' := ({ s with count := s.count + 1 }, upd u p (some ⟨[], E.now, E.now⟩))) ?_).trans rfl
    unfold catch_ tryX
    rw [show (do low ((dW E W).look p); return none : DM Dk (Option T)) (s, u) = (.error noFile, s, u) by rw [bind_run, low_of l]]
    show (do set_ fun s : Mdir => { s with count := s.count + 1 }; catch_ _ _ _ : DM Dk (Option T)) (s, u) = _
    rw [bind_of (set_run _ _)]
    exact catch_ok ((bind_of (low_of o)).trans rfl)
/-- From the closed file in tmp to the end -/
def tailOf (W : MdW Dk T) (p dest : T) : DM Dk Unit := catch_ (W.isA "OSError") (do
      if (← catch_ (fun e => W.isA "AttributeError" e || W.isA "PermissionError" e) (do low (W.link p dest); return true) fun _ => do low (W.rename p dest); return false) = true then low (W.remove p))
    fun e => do
      low (W.remove p)
      if W.errno "EEXIST" e = true then raise (clashE (cs "Name clash with existing message: " ++ dest)) else raise e
theorem tail_run (s : Mdir) (u : Dk) (p dest : T) (x : Fil) (hp : u p = none) (hne : p ≠ dest) : tailOf (dW E W) p dest (s, upd u p (some x)) =
    if (u dest).isSome = true then (.error (clashE (cs "Name clash with existing message: " ++ dest)), s, u) else (.ok (), s, upd u dest (some x)) := by
  have at_dest : upd u p (some x) dest = u dest := by unfold upd; rw [if_neg (Ne.symm hne)]
  have rm : ∀ v : Dk, (v p).isSome = true → (dW E W).remove p v = (.ok (), upd v p none) := fun v h => by
    show (if (v p).isSome = true then _ else _ : Py Unit × Dk) = _; rw [if_pos h]
  have lk : (dW E W).link p dest (upd u p (some x)) = if (u dest).isSome = true then (.error isFile, upd u p (some x)) else (.ok (), upd (upd u p (some x)) dest (some x)) := by
    show (match upd u p (some x) p with | some y => if (upd u p (some x) dest).isSome = true then (.error isFile, upd u p (some x)) else (.ok (), upd (upd u p (some x)) dest (some y)) | none => (.error noFile, _) : Py Unit × Dk) = _
    rw [upd_at]; dsimp only; rw [at_dest]
  by_cases h : (u dest).isSome = true
  · rw [if_pos h]; rw [if_pos h] at lk
    unfold tailOf
    have e1 : (do
      if (← catch_ (fun e => (dW E W).isA "AttributeError" e || (dW E W).isA "PermissionError" e) (do low ((dW E W).link p dest); return true) fun _ => do low ((dW E W).rename p dest); return false) = true then low ((dW E W).remove p) : DM Dk Unit) (s, upd u p (some x)) = (.error isFile, s, upd u p (some x)) := by
      have : (catch_ (fun e => (dW E W).isA "AttributeError" e || (dW E W).isA "PermissionError" e) (do low ((dW E W).link p dest); return true) fun _ => do low ((dW E W).rename p dest); return false : DM Dk Bool) (s, upd u p (some x)) = (.error isFile, s, upd u p (some x)) := by
        unfold catch_ tryX
        rw [show (do low ((dW E W).link p dest); return true : DM Dk Bool) (s, upd u p (some x)) = (.error isFile, s, upd u p (some x)) by rw [bind_run, low_of lk]]
        rfl
      rw [bind_run, this]
    unfold catch_ at e1 ⊢
    unfold tryX at e1 ⊢
    rw [e1]
    show (do low ((dW E W).remove p); raise (clashE (cs "Name clash with existing message: " ++ dest)) : DM Dk Unit) (s, upd u p (some x)) = _
    rw [bind_of (low_of (rm _ (by rw [upd_at]; rfl))), upd_upd, same_upd u p hp]; rfl
  · rw [if_neg h]; rw [if_neg h] at lk
    unfold tailOf
    refine catch_ok ?_
    refine (bind_of (a := true) (s' := (s, upd (upd u p (some x)) dest (some x))) (catch_ok ((bind_of (low_of lk)).trans rfl))).trans ?_
    have : upd (upd (upd u p (some x)) dest (some x)) p none = upd u dest (some x) := by
      funext q; unfold upd
      by_cases h1 : q = p
      · subst h1; rw [if_pos rfl, if_neg hne, hp]
      · rw [if_neg h1, if_neg h1]
    show low ((dW E W).remove p) (s, upd (upd u p (some x)) dest (some x)) = _
    rw [low_of (rm _ (by unfold upd; rw [if_neg hne, if_pos rfl]; rfl)), this]
theorem addReal_proven : AddReal := by
  intro E W n m b d i t s u hm hp hc
  have hd : d = "new" ∨ d = "cur" := by cases hm with | bytes => exact .inl rfl | email => exact .inl rfl | maildir _ _ _ _ h => exact h
  have cr := create_run (E := E) (W := W) s u hp
  have hk := key_ok E s.count
  refine ⟨fun h => (hk 47 h).1 rfl, fun h => (hk 58 h).2 rfl, ?_⟩
  have hdest : ∀ y : T, y.head? ≠ some 47 → pj (pj s.path (cs d)) y = inDir s.path d y := by
    intro y hy; rcases hd with rfl | rfl <;> exact pj_in s.path hp _ (by decide) (by decide) (by decide) y hy
  have head : ∀ y : T, (keyOf E s.count ++ y).head? ≠ some 47 := by
    intro y h
    obtain ⟨c, r, e⟩ := List.exists_cons_of_ne_nil (key_ne E s.count)
    rw [e] at h; simp at h; exact (hk c (by rw [e]; simp)).1 h
  have hname : (if i = [] then keyOf E s.count else keyOf E s.count ++ 58 :: i) = keyOf E s.count ++ if 58 :: i = [58] then [] else 58 :: i := by
    by_cases e : i = [] <;> simp [e]
  have hne := dir_ne (p := s.path) (x := keyOf E s.count) (y := if i = [] then keyOf E s.count else keyOf E s.count ++ 58 :: i) hd
  have tl := tail_in s.path "tmp" (keyOf E s.count) fun x h => (hk x h).1
  generalize hP : inDir s.path "tmp" (keyOf E s.count) = p at cr hne tl ⊢
  generalize hD : inDir s.path d (if i = [] then keyOf E s.count else keyOf E s.count ++ 58 :: i) = dest at hne ⊢
  have rest : u p = none → Md.add (dW E W) n m (s, u) = (match tailOf (dW E W) p dest ({ s with count := s.count + 1 }, upd u p (some ⟨b, E.now, t⟩)) with | (.ok _, s') => (.ok (keyOf E s.count), s') | (.error e, s') => (.error e, s')) := by
    intro h
    rw [if_neg (by rw [h]; simp)] at cr
    unfold Md.add
    refine (bind_of cr).trans ?_
    refine (bind_of (a := ()) (s' := ({ s with count := s.count + 1 }, upd u p (some ⟨b, E.now, E.now⟩))) (catch_ok (low_of (dump_run hm n p u)))).trans ?_
    refine (bind_of (a := ()) (s' := ({ s with count := s.count + 1 }, upd u p (some ⟨b, E.now, E.now⟩))) rfl).trans ?_
    refine (bind_of (self_run _)).trans ?_
    have hu : first s.colon (psplit p).2 = keyOf E s.count := by rw [tl, hc, key_first]
    have fin : ∀ r : Py Unit × Mdir × Dk, tailOf (dW E W) p dest ({ s with count := s.count + 1 }, upd u p (some ⟨b, E.now, t⟩)) = r →
        (do tailOf (dW E W) p dest; return keyOf E s.count : DM Dk T) ({ s with count := s.count + 1 }, upd u p (some ⟨b, E.now, t⟩)) = (match r with | (.ok _, s') => (.ok (keyOf E s.count), s') | (.error e, s') => (.error e, s')) := by
      rintro ⟨e | a, s'⟩ hr <;> rw [bind_run, hr] <;> rfl
    cases hm with
    | bytes b =>
      have hD : pj (pj s.path (cs "new")) (first s.colon (psplit p).2 ++ []) = dest := by rw [hu, hdest _ (head _), ← hD]; simp
      show (do (pure () : DM Dk Unit); tailOf (dW E W) p (pj (pj s.path (cs "new")) (first s.colon (psplit p).2 ++ [])); return first s.colon (psplit p).2 : DM Dk T) ({ s with count := s.count + 1 }, upd u p (some ⟨b, E.now, E.now⟩)) = _
      rw [hD, hu]
      exact fin _ rfl
    | email m =>
      have hD : pj (pj s.path (cs "new")) (first s.colon (psplit p).2 ++ []) = dest := by rw [hu, hdest _ (head _), ← hD]; simp
      show (do (pure () : DM Dk Unit); tailOf (dW E W) p (pj (pj s.path (cs "new")) (first s.colon (psplit p).2 ++ [])); return first s.colon (psplit p).2 : DM Dk T) ({ s with count := s.count + 1 }, upd u p (some ⟨E.flat m.id, E.now, E.now⟩)) = _
      rw [hD, hu]
      exact fin _ rfl
    | maildir m d i t h2 =>
      have hD : pj (pj s.path (cs d)) (first s.colon (psplit p).2 ++ if s.colon :: i = [s.colon] then [] else s.colon :: i) = dest := by rw [hu, hc, hdest _ (head _), ← hD, hname]
      show (do let a ← low ((dW E W).atime p); low ((dW E W).utime p a t); tailOf (dW E W) p (pj (pj s.path (cs d)) (first s.colon (psplit p).2 ++ if s.colon :: i = [s.colon] then [] else s.colon :: i)); return first s.colon (psplit p).2 : DM Dk T) ({ s with count := s.count + 1 }, upd u p (some ⟨E.flat m.id, E.now, E.now⟩)) = _
      rw [hD, hu]
      have e1 : (dW E W).atime p (upd u p (some ⟨E.flat m.id, E.now, E.now⟩)) = (.ok E.now, upd u p (some ⟨E.flat m.id, E.now, E.now⟩)) := by
        show (match upd u p (some ⟨E.flat m.id, E.now, E.now⟩) p with | some x => (.ok x.atime, _) | none => (.error noFile, _) : Py F64 × Dk) = _
        rw [upd_at]
      have e2 : (dW E W).utime p E.now t (upd u p (some ⟨E.flat m.id, E.now, E.now⟩)) = (.ok (), upd u p (some ⟨E.flat m.id, E.now, t⟩)) := by
        show (match upd u p (some ⟨E.flat m.id, E.now, E.now⟩) p with | some x => (.ok (), upd (upd u p (some ⟨E.flat m.id, E.now, E.now⟩)) p (some ⟨x.data, E.now, t⟩)) | none => (.error noFile, _) : Py Unit × Dk) = _
        rw [upd_at]; dsimp only; rw [upd_upd]
      rw [bind_of (low_of e1), bind_of (low_of e2)]; exact fin _ rfl
  refine ⟨fun h => ?_, fun h h2 => ?_, fun h h2 => ?_⟩
  · have h : (u p).isSome = true := by cases e : u p with | none => exact absurd e h | some x => rfl
    rw [if_pos h] at cr
    show Md.add (dW E W) n m (s, u) = _
    unfold Md.add; rw [bind_run, cr]
  · have h2 : (u dest).isSome = true := by cases e : u dest with | none => exact absurd e h2 | some x => rfl
    show Md.add (dW E W) n m (s, u) = _
    rw [rest h, tail_run _ u p dest _ h hne, if_pos h2]
  · show Md.add (dW E W) n m (s, u) = _
    rw [rest h, tail_run _ u p dest _ h hne, if_neg (by rw [h2]; simp)]

/-! ### Wrong versions -/

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def e0 : Env := ⟨fl 5, cs "h/a", 7, fun _ => [97, 10]⟩
def k0 : T := cs "5.M0P7Q1.h\\057a"
def s0 : Mdir := ⟨cs "p", none, cs "p/tmp", cs "p/new", cs "p/cur", [], fl 0, fl 0, fl 0, tenth, 58, 1, none⟩
/-- Steps that `add` does not take; all raise. -/
def wZ : MdW Dk T := {
  fcntl := true, hasFsync := true, isA := fun _ _ => false, errno := fun _ _ => false, nameOf := id, lockf := fun _ _ => raise noFile, openF := fun _ _ => raise noFile, time := raise noFile, host := raise noFile, pid := raise noFile
  link := fun _ _ => raise noFile, rename := fun _ _ => raise noFile, unlink := fun _ => raise noFile, remove := fun _ => raise noFile, exists_ := fun _ => raise noFile, flush := fun _ => raise noFile, fileno := fun _ => raise noFile, fsync := fun _ => raise noFile, close := fun _ => raise noFile
  box := { isA := fun _ _ => false, expanduser := fun _ => raise noFile, abspath := fun _ => raise noFile, lock := raise noFile, close := raise noFile, remove := fun _ => raise noFile, discard := fun _ => raise noFile, setitem := fun _ _ => raise noFile, getitem := fun _ => raise noFile
           getMessage := fun _ => raise noFile, getBytes := fun _ => raise noFile, getFile := fun _ => raise noFile, pop := fun _ => raise noFile, keys := raise noFile, iterkeys := raise noFile, itervalues := raise noFile, iteritems := raise noFile, nextKey := fun _ => raise noFile, nextVal := fun _ => raise noFile
           nextPair := fun _ => raise noFile, truth := fun _ => raise noFile, build := fun _ _ => raise noFile, closeF := fun _ => raise noFile, parse := fun _ => raise noFile, asString := fun _ => raise noFile, has := fun _ _ => raise noFile, ask := fun _ _ => raise noFile, iter := fun _ => raise noFile
           flatten := fun _ _ => raise noFile, warn := fun _ => raise noFile, getvalue := fun _ => raise noFile, readline := fun _ => raise noFile, write := fun _ => raise noFile, linesep := [10], append := false }
  seek := fun _ _ _ => raise noFile, tell := fun _ => raise noFile, read := fun _ _ => raise noFile, readline := fun _ => raise noFile, write := fun _ _ => raise noFile, truncate := fun _ _ => raise noFile, stat := fun _ => raise noFile, chmod := fun _ _ => raise noFile, chown := fun _ _ _ => raise noFile
  gmtime := raise noFile, asctime := fun _ => raise noFile, asStr := fun _ _ => raise noFile, visible := fun _ => raise noFile, tellIn := fun _ => raise noFile, seekIn := fun _ _ => raise noFile, encodeObj := fun _ _ => raise noFile, order := id, linesep := [10]
  now := raise noFile, mtime := fun _ => raise noFile, atime := fun _ => raise noFile, utime := fun _ _ _ => raise noFile, isdir := fun _ => raise noFile, listdir := fun _ => raise noFile, mkdir := fun _ => raise noFile, rmdir := fun _ => raise noFile, look := fun _ => raise noFile
  osOpen := fun _ => raise noFile, osClose := fun _ => raise noFile, walk := fun _ => raise noFile, walkNext := fun _ => raise noFile, build := fun _ _ => raise noFile, setSub := fun _ _ => raise noFile, setInf := fun _ _ => raise noFile, setDat := fun _ _ => raise noFile }
/-- A law leaves one outcome. -/
theorem add_at {f : AddFn} (h : AddLaw f) {E : Env} {m : MIn} {b : B} {d : String} {i : T} {t : F64} (hm : Msg E m b d i t) (u : Dk) : f (dW E wZ) 9 m (s0, u) = Md.add (dW E wZ) 9 m (s0, u) := by
  obtain ⟨_, _, a1, a2, a3⟩ := h E wZ 9 m b d i t s0 u hm (by decide) rfl
  obtain ⟨_, _, b1, b2, b3⟩ := addReal_proven E wZ 9 m b d i t s0 u hm (by decide) rfl
  by_cases h1 : u (inDir s0.path "tmp" (keyOf E s0.count)) = none
  · by_cases h2 : u (inDir s0.path d (if i = [] then keyOf E s0.count else keyOf E s0.count ++ 58 :: i)) = none
    · exact (a3 h1 h2).trans (b3 h1 h2).symm
    · exact (a2 h1 h2).trans (b2 h1 h2).symm
  · exact (a1 h1).trans (b1 h1).symm
/-- What can be seen: the key, the counter, and the files at some paths -/
def seeR (r : Py T × Mdir × Dk) : Option T × Int × List (Option Fil) := (match r.1 with | .ok k => some k | .error _ => none, r.2.1.count,
  [cs "p/tmp/" ++ k0, cs "p/new/" ++ k0, cs "p/new/" ++ k0 ++ cs ":2,S", cs "p/cur/" ++ k0 ++ cs ":2,S"].map r.2.2)
def fulls : List T → Dk := fun l p => if p ∈ l then some ⟨[1], fl 1, fl 1⟩ else none
def mB : MIn := ⟨.bytes [97, 10], none⟩
def mM : MIn := ⟨.email ⟨0, none, none, none⟩, some (cs "cur", cs "2,S", fl 9)⟩
/-- The message goes into new, whatever its directory is; the file in tmp stays; the date is not set; a file with the name is overwritten; the slash of the host is `_`; the key has the info; the counter stays; a file in tmp with the name is not seen -/
theorem add_wrong :
    ¬AddLaw (fun W n m => Md.add W n { m with md := m.md.map fun x => (cs "new", x.2) }) ∧
    ¬AddLaw (fun W n m => Md.add { W with remove := fun _ => pure () } n m) ∧
    ¬AddLaw (fun W n m => Md.add { W with utime := fun _ _ _ => pure () } n m) ∧
    ¬AddLaw (fun W n m => Md.add { W with link := fun a b u => (.ok (), upd u b (u a)) } n m) ∧
    ¬AddLaw (fun W n m => Md.add { W with host := do return (← W.host).map fun c => if c = 47 then 95 else c } n m) ∧
    ¬AddLaw (fun W n m => do let k ← Md.add W n m; return k ++ (match m.md with | some (_, i, _) => 58 :: i | none => [])) ∧
    ¬AddLaw (fun W n m s => let r := Md.add W n m s; (r.1, { r.2.1 with count := s.1.count }, r.2.2)) ∧
    ¬AddLaw (fun W n m => Md.add { W with look := fun _ => raise noFile, openF := fun p _ u => (.ok p, upd u p (some ⟨[], fl 5, fl 5⟩)) } n m) :=
  have b := Msg.bytes (E := e0) [97, 10]
  have m := Msg.maildir (E := e0) ⟨0, none, none, none⟩ "cur" (cs "2,S") (fl 9) (.inr rfl)
  ⟨fun h => no (congrArg seeR (add_at h (m := mM) m (fulls []))), fun h => no (congrArg seeR (add_at h (m := mB) b (fulls []))), fun h => no (congrArg seeR (add_at h (m := mM) m (fulls []))),
   fun h => no (congrArg seeR (add_at h (m := mB) b (fulls [cs "p/new/" ++ k0]))), fun h => no (congrArg seeR (add_at h (m := mB) b (fulls []))), fun h => no (congrArg seeR (add_at h (m := mM) m (fulls []))),
   fun h => no (congrArg seeR (add_at h (m := mB) b (fulls []))), fun h => no (congrArg seeR (add_at h (m := mB) b (fulls [cs "p/tmp/" ++ k0])))⟩
end PyLean.TextLibs.Rt.Mda
