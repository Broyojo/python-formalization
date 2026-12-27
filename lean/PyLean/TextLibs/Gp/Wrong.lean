import PyLean.TextLibs.Gp.Tape

/-!
Wrong functions for the bodies of Path.lean, each refuted by the statement of the body it is a wrong version of, in the scripted world.
-/

namespace PyLean.TextLibs.Gp

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

theorem wrong {A : Type → Type} {S : Steps A} {p f : Fn A} (h : Exact S p) (a : A V) (s : St) (hne : f scripted a s ≠ p scripted a s) : ¬Is S f :=
  fun hf => hne (h.2 f hf St V scripted a s)

def boom : Act := .exc "OSError" "x"

section
variable {σ O : Type}

/-! `exists` and `lexists` -/
def exW1 (fn : String) : Fn One := fun W p => tryX (do let _ ← g W fn [p]; return W.bool true) (fun e => W.excIs "OSError" e) fun _ => pure (W.bool false)
def exW2 (fn : String) : Fn One := fun W p => tryX (do let _ ← g W fn [p]; return W.bool true) (fun _ => true) fun _ => pure (W.bool false)
def exW3 (fn : String) : Fn One := fun W p => tryX (do let r ← g W fn [p]; let b ← W.truth r; return W.bool b) (osOrValue W) fun _ => pure (W.bool false)
def exW4 (_ : String) : Fn One := fun W p => existsP "os.access" W p

theorem exists_wrong (fn : String) (h : fn = "os.stat" ∨ fn = "os.lstat") :
    ¬Is (ExistsSteps fn) (exW1 fn) ∧ ¬Is (ExistsSteps fn) (exW2 fn) ∧ ¬Is (ExistsSteps fn) (exW3 fn) ∧ ¬Is (ExistsSteps fn) (exW4 fn) := by
  rcases h with rfl | rfl <;>
  exact ⟨wrong (exists_exact _) (N 1) (on [.exc "ValueError" "x"]) (by decide +kernel), wrong (exists_exact _) (N 1) (on [.exc "TypeError" "x"]) (by decide +kernel),
    wrong (exists_exact _) (N 1) (on [.ret .none]) (by decide +kernel), wrong (exists_exact _) (N 1) (on []) (by decide +kernel)⟩

/-! `isfile`, `isdir` and `islink` -/
/-- The attribute and the test are inside the `try`. -/
def moW1 (fn test : String) : Fn One := fun W p =>
  tryX (do let st ← g W fn [p]; let m ← W.getattr st "st_mode"; g W test [m]) (osOrValue W) fun _ => pure (W.bool false)
/-- A `bool` is made of the result of the test. -/
def moW2 (fn test : String) (c : {σ O : Type} → XWorld σ O → Exn O → Bool) : Fn One := fun W p => do
  let r ← modeP fn test c W p
  return W.bool (← W.truth r)
/-- It is true for whatever is there. -/
def moW3 (fn _test : String) (_ : {σ O : Type} → XWorld σ O → Exn O → Bool) : Fn One := fun W p => existsP fn W p
/-- The other set of caught exceptions. -/
def moW4 (fn test : String) (c : {σ O : Type} → XWorld σ O → Exn O → Bool) : Fn One := fun W p =>
  modeP fn test (fun W e => c W e != W.excIs "AttributeError" e) W p

theorem mode_wrong (fn test : String) (c : {σ O : Type} → XWorld σ O → Exn O → Bool)
    (h : (fn = "os.stat" ∧ (test = "stat.S_ISREG" ∨ test = "stat.S_ISDIR") ∧ @c = @osOrValue) ∨ (fn = "os.lstat" ∧ test = "stat.S_ISLNK" ∧ @c = @osValueAttr)) :
    ¬Is (ModeSteps fn test c) (moW1 fn test) ∧ ¬Is (ModeSteps fn test c) (moW2 fn test c) ∧ ¬Is (ModeSteps fn test c) (moW3 fn test c) ∧
      ¬Is (ModeSteps fn test c) (moW4 fn test c) ∧ ¬Is (ModeSteps fn test c) (modeP fn "stat.S_ISFIFO" c) := by
  rcases h with ⟨rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  exact ⟨wrong (mode_exact _ _ _) (N 1) (on [.ret (N 2), boom]) (by decide +kernel), wrong (mode_exact _ _ _) (N 1) (on [.ret (N 2), .ret (I 1), .ret (I 5)]) (by decide +kernel),
    wrong (mode_exact _ _ _) (N 1) (on [.ret (N 2)]) (by decide +kernel), wrong (mode_exact _ _ _) (N 1) (on [.exc "AttributeError" "x"]) (by decide +kernel),
    wrong (mode_exact _ _ _) (N 1) (on [.ret (N 2)]) (by decide +kernel)⟩

/-! `isjunction` and `isdevdrive` -/
def neW1 : Fn One := fun W _ => pure (W.bool false)
def neW2 : Fn One := fun W p => tryX (neverP W p) (fun _ => true) fun _ => pure (W.bool false)
def neW3 : Fn One := fun W p => do let r ← g W "os.fspath" [p]; return W.bool (← W.truth r)

theorem never_wrong : ¬Is NeverSteps neW1 ∧ ¬Is NeverSteps neW2 ∧ ¬Is NeverSteps neW3 :=
  ⟨wrong never_exact (N 1) (on []) (by decide +kernel), wrong never_exact (N 1) (on [.exc "TypeError" "x"]) (by decide +kernel),
    wrong never_exact (N 1) (on [.ret (S "a")]) (by decide +kernel)⟩

/-! `getsize`, `getmtime`, `getatime` and `getctime` -/
def stW1 (attr : String) : Fn One := fun W p => do let st ← g W "os.lstat" [p]; W.getattr st attr
def stW2 (attr : String) : Fn One := fun W p => tryX (statP attr W p) (osOrValue W) fun _ => pure (W.int 0)

theorem stat_wrong (attr : String) (h : attr ∈ ["st_size", "st_mtime", "st_atime", "st_ctime"]) :
    ¬Is (StatSteps attr) (stW1 attr) ∧ ¬Is (StatSteps attr) (stW2 attr) ∧ ∀ other ∈ ["st_size", "st_mtime", "st_atime", "st_ctime"], other ≠ attr →
      ¬Is (StatSteps attr) (statP other) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  refine ⟨?_, ?_, fun other ho hne => ?_⟩
  · rcases h with rfl | rfl | rfl | rfl <;> exact wrong (stat_exact _) (N 1) (on []) (by decide +kernel)
  · rcases h with rfl | rfl | rfl | rfl <;> exact wrong (stat_exact _) (N 1) (on [boom]) (by decide +kernel)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases h with rfl | rfl | rfl | rfl <;> rcases ho with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | exact wrong (stat_exact _) (N 1) (on [.ret (N 2)]) (by decide +kernel)

/-! `samestat`, `samefile` and `sameopenfile` -/
/-- The device first; only the inode; a `bool` of the result. -/
def ssW1 : Fn Two := fun W (a, b) => do
  let r ← W.op .eq [← W.getattr a "st_dev", ← W.getattr b "st_dev"]
  if ← W.truth r then W.op .eq [← W.getattr a "st_ino", ← W.getattr b "st_ino"] else return r
def ssW2 : Fn Two := fun W (a, b) => do W.op .eq [← W.getattr a "st_ino", ← W.getattr b "st_ino"]
def ssW3 : Fn Two := fun W a => do return W.bool (← W.truth (← samestatP W a))

theorem samestat_wrong : ¬Is SamestatSteps ssW1 ∧ ¬Is SamestatSteps ssW2 ∧ ¬Is SamestatSteps ssW3 :=
  ⟨wrong samestat_fixes.exact (N 1, N 2) (on []) (by decide +kernel), wrong samestat_fixes.exact (N 1, N 2) (on [.ret (I 1), .ret (I 1)]) (by decide +kernel),
    wrong samestat_fixes.exact (N 1, N 2) (on [.ret (N 3), .ret (N 4), .ret (I 0), .ret (I 0)]) (by decide +kernel)⟩

/-- With the other call; equal arguments are the same file without a call; an error is False; the arguments the other way round. -/
def sfW1 (fn : String) : Fn Two := fun W a => samefileP (if fn = "os.stat" then "os.lstat" else "os.stat") W a
def sfW2 (fn : String) : Fn Two := fun W a => do if ← eqB W.toOWorld a.1 a.2 then return W.bool true else samefileP fn W a
def sfW3 (fn : String) : Fn Two := fun W a => tryX (samefileP fn W a) (osOrValue W) fun _ => pure (W.bool false)
def sfW4 (fn : String) : Fn Two := fun W a => samefileP fn W (a.2, a.1)

theorem samefile_wrong (fn : String) (h : fn = "os.stat" ∨ fn = "os.fstat") :
    ¬Is (SamefileSteps fn) (sfW1 fn) ∧ ¬Is (SamefileSteps fn) (sfW2 fn) ∧ ¬Is (SamefileSteps fn) (sfW3 fn) ∧ ¬Is (SamefileSteps fn) (sfW4 fn) := by
  rcases h with rfl | rfl <;>
  exact ⟨wrong (samefile_exact _) (N 1, N 2) (on []) (by decide +kernel), wrong (samefile_exact _) (I 1, I 1) (on []) (by decide +kernel),
    wrong (samefile_exact _) (N 1, N 2) (on [boom]) (by decide +kernel), wrong (samefile_exact _) (N 1, N 2) (on []) (by decide +kernel)⟩

/-! `commonprefix` -/
/-- `os.fspath` always; `s1[:i]` with one more item; no comparison of the last items; `None` for nothing. -/
def cpW1 (n : Nat) : Fn One := fun W m => cprefixP n { W with isinst := fun _ _ => pure false } m
def cpW2 (n : Nat) : Fn One := fun W m => cprefixP n { W with op := fun o l => match o, l with
  | .slice, [a, b, c] => do let c ← W.op .add [c, W.int 1]; W.op .slice [a, b, c]
  | _, _ => W.op o l } m
def cpW3 (n : Nat) : Fn One := fun W m => do if ← W.truth m then cprefixP n W m else return W.none
def cpW4 (n : Nat) : Fn One := fun W m => cprefixP n { W with call := fun f l => do let r ← W.call f l; W.call f [r] } m

theorem cprefix_wrong : (¬∀ n, Is (CprefixSteps n) (cpW1 n)) ∧ (¬∀ n, Is (CprefixSteps n) (cpW2 n)) ∧ (¬∀ n, Is (CprefixSteps n) (cpW3 n)) ∧ (¬∀ n, Is (CprefixSteps n) (cpW4 n)) := by
  have E := (cprefix_fixes 5).exact
  exact ⟨fun h => wrong E (.list (.chain [.list (.chain [S "a"])])) (on [.ret (S "a"), .ret (S "b")]) (by decide +kernel) (h 5),
    fun h => wrong E (.list (.chain [.list (.chain [S "a"])])) (on [.ret (S "a"), .ret (S "b")]) (by decide +kernel) (h 5), fun h => wrong E .none (on []) (by decide +kernel) (h 5),
    fun h => wrong E (.list (.chain [.list (.chain [S "a"])])) (on [.ret (S "a"), .ret (S "b")]) (by decide +kernel) (h 5)⟩

/-- Without the warning; the warning after the result; the warning only for something. -/
def coW1 (n : Nat) : Fn One := cprefixP n
def coW2 (n : Nat) : Fn One := fun W m => do
  let r ← cprefixP n W m
  let _ ← commonprefixP n W (W.str [])
  return r
def coW3 (n : Nat) : Fn One := fun W m => do if ← W.truth m then commonprefixP n W m else return W.str []

theorem commonprefix_wrong : (¬∀ n, Is (CommonprefixSteps n) (coW1 n)) ∧ (¬∀ n, Is (CommonprefixSteps n) (coW2 n)) ∧ (¬∀ n, Is (CommonprefixSteps n) (coW3 n)) := by
  exact ⟨fun h => wrong (commonprefix_exact 5) .none (on []) (by decide +kernel) (h 5), fun h => wrong (commonprefix_exact 5) (N 1) (on []) (by decide +kernel) (h 5),
    fun h => wrong (commonprefix_exact 5) .none (on []) (by decide +kernel) (h 5)⟩

/-! `_splitext` -/
/-- A leading dot starts an extension; the first dot; `altsep` is not used; the extension without its dot. -/
def seW1 (_ : Nat) : Fn Four := fun W (p, sep, _, extsep) => do
  let i ← W.op (.meth "rfind") [p, sep]
  let dot ← W.op (.meth "rfind") [p, extsep]
  if ← W.truth (← W.prim ">" [dot, i]) then
    return W.tuple [← W.op .slice [p, W.none, dot], ← W.op .slice [p, dot, W.none]]
  else wholeP W p
def seW2 (n : Nat) : Fn Four := fun W a => splitextP n W (a.1, a.2.1, W.none, a.2.2.2)
def seW3 (n : Nat) : Fn Four := fun W a => splitextP n { W with op := fun o l => match o, l with
  | .slice, [p, b, c] => if W.isNone c then do let b ← W.op .add [b, W.int 1]; W.op .slice [p, b, c] else W.op o l
  | _, _ => W.op o l } a
def seW4 (n : Nat) : Fn Four := fun W a => do let _ ← splitextP n W a; return W.tuple [a.1, W.str []]

theorem splitext_wrong : (¬∀ n, Is (SplitextSteps n) (seW1 n)) ∧ (¬∀ n, Is (SplitextSteps n) (seW2 n)) ∧ (¬∀ n, Is (SplitextSteps n) (seW3 n)) ∧ (¬∀ n, Is (SplitextSteps n) (seW4 n)) := by
  exact ⟨fun h => wrong (splitext_exact 5) (S ".a", S "/", .none, S ".") (on []) (by decide +kernel) (h 5), fun h => wrong (splitext_exact 5) (S "a.a\\b", S "/", S "\\", S ".") (on []) (by decide +kernel) (h 5),
    fun h => wrong (splitext_exact 5) (S "a.b", S "/", .none, S ".") (on []) (by decide +kernel) (h 5), fun h => wrong (splitext_exact 5) (S "a.b", S "/", .none, S ".") (on []) (by decide +kernel) (h 5)⟩

/-! `_check_arg_types` -/
/-- The mixing is found first; only the first argument is looked at; the name without quotes; `bytearray` and others pass. -/
def ckW1 : Fn Named := fun W a => do
  let l ← (a.2.mapM fun x => W.isinst x "str")
  if true ∈ l ∧ false ∈ l then raise (W.exc "TypeError" (cs "Can't mix strings and bytes in path components")) else checkP W a
def ckW2 : Fn Named := fun W a => checkP W (a.1, a.2.take 1)
def ckW3 : Fn Named := fun W a => checkP { W with prim := fun _ l => pure (l.headD W.none) } a
def ckW4 : Fn Named := fun W a => tryX (checkP W a) (fun _ => true) fun _ => pure W.none

theorem check_wrong : ¬Is CheckSteps ckW1 ∧ ¬Is CheckSteps ckW2 ∧ ¬Is CheckSteps ckW3 ∧ ¬Is CheckSteps ckW4 :=
  ⟨wrong check_exact (S "f", [S "a", I 1]) (on []) (by decide +kernel), wrong check_exact (S "f", [S "a", I 1]) (on []) (by decide +kernel),
    wrong check_exact (S "f", [S "a", I 1]) (on []) (by decide +kernel), wrong check_exact (S "f", [S "a", I 1]) (on []) (by decide +kernel)⟩

/-! `__reduce__` -/
def rdW1 : Fn One := fun W self => W.getattr self "__name__"
def rdW2 : Fn One := fun W self => do W.getattr (← W.getattr self "__class__") "__qualname__"
def rdW3 : Fn One := fun W self => W.getattr self "__class__"

theorem reduce_wrong : ¬Is ReduceSteps rdW1 ∧ ¬Is ReduceSteps rdW2 ∧ ¬Is ReduceSteps rdW3 :=
  ⟨wrong reduce_exact (N 1) (on [.ret (N 2)]) (by decide +kernel), wrong reduce_exact (N 1) (on [.ret (N 2)]) (by decide +kernel),
    wrong reduce_exact (N 1) (on [.ret (N 2)]) (by decide +kernel)⟩

end
end PyLean.TextLibs.Gp
