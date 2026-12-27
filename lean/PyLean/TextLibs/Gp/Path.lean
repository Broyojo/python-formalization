import PyLean.TextLibs.Gp.Base

/-!
The functions of Lib/genericpath.py, CPython 3.15.2, over arbitrary objects. `os.stat`, `os.lstat`, `os.fstat`, `os.fspath`, the
functions of `stat`, `warnings.warn`, `min`, `max`, `map` and `tuple` are calls of globals; every call and every operation on an object can
raise, change anything and answer differently the next time (JsonMod/AnyProg.lean).

For each body `xP` the steps `XSteps` say what an outcome `R` must be, from step to step: `Then r R k` is "an exception of `r` is `R`, and
after a value the rest is `k`". `Exact` (Base.lean) says that `xP` fulfils them and that nothing else does.

Limits: the globals are those of the module when it was imported (`os.stat` that is missing is a call that raises `AttributeError`); the
recursion limit, `MemoryError`, signals and `__context__`.
-/

namespace PyLean.TextLibs.Gp

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

abbrev One (O : Type) := O
abbrev Two (O : Type) := O × O
abbrev Four (O : Type) := O × O × O × O

section
variable {σ O β : Type}

/-- `f(args)` for a global `f`. -/
abbrev g (W : XWorld σ O) (f : String) (args : List O) : JM σ O O := W.call (W.glob f) args

/-- `except (OSError, ValueError)`. -/
def osOrValue (W : XWorld σ O) (e : Exn O) : Bool := W.excIs "OSError" e || W.excIs "ValueError" e
/-- `except (OSError, ValueError, AttributeError)`. -/
def osValueAttr (W : XWorld σ O) (e : Exn O) : Bool := osOrValue W e || W.excIs "AttributeError" e
end

/-! ### The tests of a path, :17-82 -/

/-- `exists` (:17-23) with `os.stat`, `lexists` (:27-33) with `os.lstat`. -/
def existsP (fn : String) : Fn One := fun W path =>
  tryX (do let _ ← g W fn [path]; return W.bool true) (osOrValue W) fun _ => pure (W.bool false)

/-- `fn(path)` is called once. True if it gives anything; False if it raises an `OSError` or a `ValueError`; another exception goes out. -/
def ExistsSteps (fn : String) : Steps One := fun W path s R =>
  Tries (W.call (W.glob fn) [path] s) (osOrValue W) R (fun _ s => R = (.ok (W.bool true), s)) fun _ s => R = (.ok (W.bool false), s)

theorem exists_exact (fn : String) : Exact (ExistsSteps fn) (existsP fn) := by
  refine Fixes.exact fun σ O W path s R => ?_
  rw [← then_last (existsP fn W path s) R]
  simp only [existsP, ExistsSteps, then_try, g, bind_run]
  rcases W.call (W.glob fn) [path] s with ⟨e | a, s1⟩ <;> simp only [tries_ok, tries_error, pure_run, then_ok]

/-- `isfile` (:37-43), `isdir` (:49-55), `islink` (:61-67): `st = fn(path)` in a `try`, then `test(st.st_mode)`. -/
def modeP (fn test : String) (caught : {σ O : Type} → XWorld σ O → Exn O → Bool) : Fn One := fun W path => do
  match ← tryX (some <$> g W fn [path]) (caught W) fun _ => pure none with
  | none => return W.bool false
  | some st =>
    let m ← W.getattr st "st_mode"
    g W test [m]

/-- `fn(path)` is called once; a caught exception gives False, another goes out. After a value `st` the result is what `test(st.st_mode)`
gives, as it is; an exception of the attribute or of the test goes out, also one of a class that is caught before. -/
def ModeSteps (fn test : String) (caught : {σ O : Type} → XWorld σ O → Exn O → Bool) : Steps One := fun W path s R =>
  Tries (W.call (W.glob fn) [path] s) (caught W) R (fun st s => Then (W.getattr st "st_mode" s) R fun m s => R = W.call (W.glob test) [m] s)
    fun _ s => R = (.ok (W.bool false), s)

theorem mode_exact (fn test : String) (caught : {σ O : Type} → XWorld σ O → Exn O → Bool) : Exact (ModeSteps fn test caught) (modeP fn test caught) := by
  refine Fixes.exact fun σ O W path s R => ?_
  rw [← then_last (modeP fn test caught W path s) R]
  simp only [modeP, ModeSteps, then_bind, then_try, g]
  have : (some <$> W.call (W.glob fn) [path] : JM σ O (Option O)) s = (W.call (W.glob fn) [path] >>= fun a => pure (some a)) s := rfl
  rw [this, bind_run]
  rcases W.call (W.glob fn) [path] s with ⟨e | a, s1⟩
  · simp only [tries_error, then_ok, pure_run]
  · simp only [tries_ok, then_ok, pure_run, then_bind]
    simp only [then_last]

/-- `isjunction` (:71-75) and `isdevdrive` (:78-82): `os.fspath(path)`, then False. -/
def neverP : Fn One := fun W path => do
  let _ ← g W "os.fspath" [path]
  return W.bool false

/-- `os.fspath(path)` is called once, and its exception goes out, of any class; what it gives is not used: False. -/
def NeverSteps : Steps One := fun W path s R => Then (W.call (W.glob "os.fspath") [path] s) R fun _ s => R = (.ok (W.bool false), s)

theorem never_exact : Exact NeverSteps neverP := by
  refine Fixes.exact fun σ O W path s R => ?_
  rw [← then_last (neverP W path s) R]
  simp only [neverP, NeverSteps, then_bind, then_pure]

/-- `getsize` (:85-87), `getmtime` (:90-92), `getatime` (:95-97), `getctime` (:100-102). -/
def statP (attr : String) : Fn One := fun W filename => do
  let st ← g W "os.stat" [filename]
  W.getattr st attr

/-- `os.stat(filename).attr`: every exception goes out. -/
def StatSteps (attr : String) : Steps One := fun W filename s R =>
  Then (W.call (W.glob "os.stat") [filename] s) R fun st s => R = W.getattr st attr s

theorem stat_exact (attr : String) : Exact (StatSteps attr) (statP attr) := by
  refine Fixes.exact fun σ O W path s R => ?_
  rw [← then_last (statP attr W path s) R]
  simp only [statP, StatSteps, then_bind]
  simp only [then_last]

/-! ### The same file, :133-157 -/

/-- `samestat(s1, s2)`. -/
def samestatP : Fn Two := fun W (s1, s2) => do
  let a ← W.getattr s1 "st_ino"
  let b ← W.getattr s2 "st_ino"
  let r ← W.op .eq [a, b]
  if ← W.truth r then
    let a ← W.getattr s1 "st_dev"
    let b ← W.getattr s2 "st_dev"
    W.op .eq [a, b]
  else return r

/-- `st_ino` of the first and then of the second are compared; if the result is false it is the result itself, and `st_dev` is not read;
else the result is that of the comparison of `st_dev`, as it is. -/
def SamestatSteps : Steps Two := fun W a s R =>
  Then (W.getattr a.1 "st_ino" s) R fun i s => Then (W.getattr a.2 "st_ino" s) R fun j s => Then (W.op .eq [i, j] s) R fun r s =>
  Then (W.truth r s) R fun t s =>
  if t then Then (W.getattr a.1 "st_dev" s) R fun i s => Then (W.getattr a.2 "st_dev" s) R fun j s => R = W.op .eq [i, j] s
  else R = (.ok r, s)

theorem samestat_fixes : Fixes SamestatSteps samestatP := fun σ O W a s R => by
  rw [← then_last (samestatP W a s) R]
  simp only [samestatP, SamestatSteps, then_bind, then_ite, then_pure]
  simp only [then_last]

/-- `samefile(f1, f2)` with `os.stat`, `sameopenfile(fp1, fp2)` with `os.fstat`. -/
def samefileP (fn : String) : Fn Two := fun W (f1, f2) => do
  let s1 ← g W fn [f1]
  let s2 ← g W fn [f2]
  samestatP W (s1, s2)

/-- `fn` of the first, then of the second, and then `samestat` of the two results; every exception goes out. -/
def SamefileSteps (fn : String) : Steps Two := fun W a s R =>
  Then (W.call (W.glob fn) [a.1] s) R fun s1 s => Then (W.call (W.glob fn) [a.2] s) R fun s2 s => SamestatSteps W (s1, s2) s R

theorem samefile_exact (fn : String) : Exact (SamefileSteps fn) (samefileP fn) := by
  refine Fixes.exact fun σ O W a s R => ?_
  rw [← then_last (samefileP fn W a s) R]
  simp only [samefileP, SamefileSteps, then_bind]
  simp only [then_last, samestat_fixes σ O W]

/-! ### `commonprefix`, :106-129 -/

section
variable {σ O β : Type}

/-- A pass of `for i, c in enumerate(s1)`: `if c != s2[i]: return s1[:i]`. -/
def prefixPass (W : XWorld σ O) (s1 s2 it : O) (i : Nat) : JM σ O (Nat ⊕ O) := do
  match ← W.next it with
  | none => return .inr s1
  | some c =>
    let d ← W.op .item [s2, W.int i]
    let r ← W.prim "!=" [c, d]
    if ← W.truth r then return .inr (← W.op .slice [s1, W.none, W.int i]) else return .inl (i + 1)

/-- `_commonprefix(m)`. -/
def cprefixP (n : Nat) : Fn One := fun W m => do
  if ← W.truth m then
    let m0 ← W.op .item [m, W.int 0]
    let parts ← if ← W.isinst m0 "list" then pure true else W.isinst m0 "tuple"
    let m ← if parts then pure m else do
      let r ← g W "map" [W.glob "os.fspath", m]
      g W "tuple" [r]
    let s1 ← g W "min" [m]
    let s2 ← g W "max" [m]
    let it ← W.op .iter [s1]
    whileX (prefixPass W s1 s2 it) n 0
  else return W.str []

/-- For a false `m` the empty `str`. Else `m[0]` is looked at: unless it is a list or a tuple, `m` is replaced by
`tuple(map(os.fspath, m))`. Then `s1 = min(m)` and `s2 = max(m)`, and the items `c` of `s1` are met in turn, each with `s2[i]` at the same
index: at the first that differs from it (the truth of `c != s2[i]`) the result is `s1[:i]`, and at the end of `s1` it is `s1`
itself. An exception of any step goes out. `n` bounds the passes: an iterator need not end. -/
def CprefixSteps (n : Nat) : Steps One := fun W m s R =>
  Then (W.truth m s) R fun t s =>
  if t then
    Then (W.op .item [m, W.int 0] s) R fun m0 s =>
    let rest (m : _) (s : _) : Prop :=
      Then (W.call (W.glob "min") [m] s) R fun s1 s => Then (W.call (W.glob "max") [m] s) R fun s2 s =>
      Then (W.op .iter [s1] s) R fun it s =>
      LoopThen (fun (i : Nat) s again done =>
        Then (W.next it s) R fun c s =>
        match c with
        | none => done s1 s
        | some c =>
          Then (W.op .item [s2, W.int i] s) R fun d s => Then (W.prim "!=" [c, d] s) R fun r s => Then (W.truth r s) R fun t s =>
          if t then Then (W.op .slice [s1, W.none, W.int i] s) R done else again (i + 1) s) R
        (fun r s => R = (.ok r, s)) n 0 s
    let ask (parts : Bool) (s : _) : Prop :=
      if parts then rest m s
      else Then (W.call (W.glob "map") [W.glob "os.fspath", m] s) R fun r s => Then (W.call (W.glob "tuple") [r] s) R rest
    Then (W.isinst m0 "list" s) R fun b s => if b then ask true s else Then (W.isinst m0 "tuple" s) R ask
  else R = (.ok (W.str (cs "")), s)

theorem prefix_loop (W : XWorld σ O) (s1 s2 it : O) (n : Nat) (s : σ) (R : Out σ O O) :
    LoopThen (fun (i : Nat) s again (done : O → σ → Prop) =>
        Then (W.next it s) R fun c s =>
        match c with
        | none => done s1 s
        | some c =>
          Then (W.op .item [s2, W.int i] s) R fun d s => Then (W.prim "!=" [c, d] s) R fun r s => Then (W.truth r s) R fun t s =>
          if t then Then (W.op .slice [s1, W.none, W.int i] s) R done else again (i + 1) s) R
        (fun r s => R = (.ok r, s)) n 0 s ↔
      Then (whileX (prefixPass W s1 s2 it) n 0 s) R fun r s => R = (.ok r, s) := by
  refine loop_iff id (fun i s again => ?_) n 0 s
  simp only [prefixPass, id, then_bind]
  refine then_congr fun c s => ?_
  cases c with
  | none => simp only [then_pure, onward_inr]
  | some c => simp only [then_bind, then_ite, then_pure, onward_inl, onward_inr]

theorem cprefix_fixes (n : Nat) : Fixes (CprefixSteps n) (cprefixP n) := fun σ O W m s R => by
  rw [← then_last (cprefixP n W m s) R]
  simp only [cprefixP, CprefixSteps, then_bind, then_ite, then_pure, g, prefix_loop, ite_true, Bool.false_eq_true, ite_false]
  rfl

/-- `commonprefix(m)`, :106-113: `warnings.warn(text, category=DeprecationWarning, stacklevel=2)`, then `_commonprefix(m)`. -/
def commonprefixP (n : Nat) : Fn One := fun W m => do
  let _ ← g W "warnings.warn" [W.str (cs "os.path.commonprefix() is deprecated. Use os.path.commonpath() for longest path prefix."),
    W.glob "DeprecationWarning", W.int 2]
  cprefixP n W m

/-- The warning comes first, whatever `m` is, and an exception of it (a filter `"error"`) goes out; then the result is that of
`_commonprefix(m)`. -/
def CommonprefixSteps (n : Nat) : Steps One := fun W m s R =>
  Then (W.call (W.glob "warnings.warn") [W.str (cs ("os.path.commonprefix() is deprecated. Use " ++
    "os.path.commonpath() for longest path prefix.")), W.glob "DeprecationWarning", W.int 2] s) R fun _ s => CprefixSteps n W m s R

theorem commonprefix_exact (n : Nat) : Exact (CommonprefixSteps n) (commonprefixP n) := by
  refine Fixes.exact fun σ O W m s R => ?_
  rw [← then_last (commonprefixP n W m s) R]
  have : ("os.path.commonprefix() is deprecated. Use " ++ "os.path.commonpath() for longest path prefix.") =
    "os.path.commonprefix() is deprecated. Use os.path.commonpath() for longest path prefix." := by decide +kernel
  simp only [commonprefixP, CommonprefixSteps, then_bind, g, this]
  simp only [then_last, cprefix_fixes n σ O W]

/-! ### `_splitext`, :167-188 -/

/-- A pass of `while filenameIndex < dotIndex`; `none` when it ends. -/
def dotsPass (W : XWorld σ O) (p extsep dot : O) (i : O) : JM σ O (O ⊕ Option O) := do
  let r ← W.prim "<" [i, dot]
  if ← W.truth r then
    let j ← W.op .add [i, W.int 1]
    let c ← W.op .slice [p, i, j]
    let r ← W.prim "!=" [c, extsep]
    if ← W.truth r then
      let a ← W.op .slice [p, W.none, dot]
      let b ← W.op .slice [p, dot, W.none]
      return .inr (some (W.tuple [a, b]))
    else return .inl (← W.prim "+=" [i, W.int 1])
  else return .inr none

/-- `return p, p[:0]`. -/
def wholeP (W : XWorld σ O) (p : O) : JM σ O O := do
  let e ← W.op .slice [p, W.none, W.int 0]
  return W.tuple [p, e]

/-- After the loop. -/
def orWhole (W : XWorld σ O) (p : O) : Option O → JM σ O O
  | some r => pure r
  | none => wholeP W p

/-- `_splitext(p, sep, altsep, extsep)`. -/
def splitextP (n : Nat) : Fn Four := fun W (p, sep, altsep, extsep) => do
  let i ← W.op (.meth "rfind") [p, sep]
  let i ← if ← W.truth altsep then do
      let j ← W.op (.meth "rfind") [p, altsep]
      g W "max" [i, j]
    else pure i
  let dot ← W.op (.meth "rfind") [p, extsep]
  let r ← W.prim ">" [dot, i]
  if ← W.truth r then
    let k ← W.op .add [i, W.int 1]
    let r ← whileX (dotsPass W p extsep dot) n k
    orWhole W p r
  else wholeP W p

/-- The passes: as long as `i < dotIndex`, `p[i:i+1]` is compared with `extsep`. If it is another one, the loop ends with
`(p[:dotIndex], p[dotIndex:])`; else `i` is one more. -/
def dotsStep (W : XWorld σ O) (p extsep dot : O) (R : Out σ O β) (i : O) (s : σ) (again : O → σ → Prop) (done : Option O → σ → Prop) : Prop :=
  Then (W.prim "<" [i, dot] s) R fun r s => Then (W.truth r s) R fun t s =>
  if t then
    Then (W.op .add [i, W.int 1] s) R fun j s => Then (W.op .slice [p, i, j] s) R fun c s =>
    Then (W.prim "!=" [c, extsep] s) R fun r s => Then (W.truth r s) R fun t s =>
    if t then
      Then (W.op .slice [p, W.none, dot] s) R fun a s => Then (W.op .slice [p, dot, W.none] s) R fun b s => done (some (W.tuple [a, b])) s
    else Then (W.prim "+=" [i, W.int 1] s) R again
  else done none s

/-- `sepIndex` is `p.rfind(sep)`, and if `altsep` is true `max` of it and `p.rfind(altsep)`; `dotIndex` is `p.rfind(extsep)`, always after
them. If `dotIndex > sepIndex`, the indices from `sepIndex + 1` on, below `dotIndex`, are met in turn (`dotsStep`), and at the first at
which `p[i:i+1]` is not `extsep` the result is `(p[:dotIndex], p[dotIndex:])`. In every other case it is `(p, p[:0])`. An exception of any
step goes out. `n` bounds the passes. -/
def SplitextSteps (n : Nat) : Steps Four := fun W a s R =>
  let (p, sep, altsep, extsep) := a
  let whole (s : _) : Prop := Then (W.op .slice [p, W.none, W.int 0] s) R fun e s => R = (.ok (W.tuple [p, e]), s)
  let rest (i : _) (s : _) : Prop :=
    Then (W.op (.meth "rfind") [p, extsep] s) R fun dot s => Then (W.prim ">" [dot, i] s) R fun r s => Then (W.truth r s) R fun t s =>
    if t then Then (W.op .add [i, W.int 1] s) R fun k s =>
      LoopThen (dotsStep W p extsep dot R) R (fun r s => (r = none → whole s) ∧ ∀ x, r = some x → R = (.ok x, s)) n k s
    else whole s
  Then (W.op (.meth "rfind") [p, sep] s) R fun i s => Then (W.truth altsep s) R fun t s =>
  if t then Then (W.op (.meth "rfind") [p, altsep] s) R fun j s => Then (W.call (W.glob "max") [i, j] s) R rest else rest i s

theorem dots_loop (W : XWorld σ O) (p extsep dot : O) (R : Out σ O β) (k : Option O → σ → Prop) (n : Nat) (i : O) (s : σ) :
    LoopThen (dotsStep W p extsep dot R) R k n i s ↔ Then (whileX (dotsPass W p extsep dot) n i s) R k := by
  refine loop_iff id (fun i s again => ?_) n i s
  simp only [dotsPass, dotsStep, id, then_bind, then_ite, then_pure, onward_inl, onward_inr]

theorem splitext_exact (n : Nat) : Exact (SplitextSteps n) (splitextP n) := by
  refine Fixes.exact fun σ O W a s R => ?_
  obtain ⟨p, sep, altsep, extsep⟩ := a
  rw [← then_last (splitextP n W (p, sep, altsep, extsep) s) R]
  have opt (r : Option O) (s : σ) : Then (orWhole W p r s) R (fun a s => R = (.ok a, s)) ↔
      ((r = none → Then (W.op .slice [p, W.none, W.int 0] s) R fun e s => R = (.ok (W.tuple [p, e]), s)) ∧ ∀ x, r = some x → R = (.ok x, s)) := by
    cases r <;> simp [orWhole, wholeP, then_bind, then_pure]
  simp only [splitextP, SplitextSteps, then_bind, then_ite, then_pure, g, dots_loop, opt]
  simp only [wholeP, then_bind, then_pure]

end

/-! ### `_check_arg_types`, :190-201 -/

/-- A name and the other arguments, which are the items of a tuple. -/
abbrev Named (O : Type) := O × List O

section
variable {σ O β : Type}

def notPathP (W : XWorld σ O) (funcname x : O) : JM σ O O := do
  let f ← W.format funcname
  let c ← W.getattr x "__class__"
  let n ← W.getattr c "__name__"
  let r ← W.prim "repr" [n]
  let r ← W.format r
  raise (W.exc "TypeError" (f ++ cs "() argument must be str, bytes, or os.PathLike object, not " ++ r))

def checkGo (W : XWorld σ O) (funcname : O) : List O → Bool → Bool → JM σ O O
  | [], hasstr, hasbytes =>
    if hasstr && hasbytes then raise (W.exc "TypeError" (cs "Can't mix strings and bytes in path components")) else return W.none
  | x :: args, hasstr, hasbytes => do
    if ← W.isinst x "str" then checkGo W funcname args true hasbytes
    else if ← W.isinst x "bytes" then checkGo W funcname args hasstr true
    else notPathP W funcname x

/-- `_check_arg_types(funcname, *args)`. -/
def checkP : Fn Named := fun W a => checkGo W a.1 a.2 false false

/-- The `TypeError` for `x`: `funcname` is formatted, then the name of `x.__class__` is read and its `repr` made. -/
def NotPathSteps (W : XWorld σ O) (funcname x : O) (s : σ) (R : Out σ O O) : Prop :=
  Then (W.format funcname s) R fun f s => Then (W.getattr x "__class__" s) R fun c s => Then (W.getattr c "__name__" s) R fun n s =>
  Then (W.prim "repr" [n] s) R fun r s => Then (W.format r s) R fun r s =>
  R = (.error (W.exc "TypeError" (f ++ cs ("() argument must be str, bytes, or " ++ "os.PathLike object, not ") ++ r)), s)

/-- The arguments are met in turn. `seen` holds the kinds that were there: `isinstance(x, str)` is asked first, and `isinstance(x, bytes)`
only if it is false; at the first argument that is neither the `TypeError` with its class goes out, whatever comes after it. When all are
one or the other, and both kinds were there, it is the `TypeError` about mixing; else the result is `None`. -/
def CheckGoSteps (W : XWorld σ O) (funcname : O) (R : Out σ O O) : List O → (seen : List String) → σ → Prop
  | [], seen, s => R = (if "str" ∈ seen ∧ "bytes" ∈ seen then .error (W.exc "TypeError" (cs "Can't mix strings and bytes in path components"))
      else .ok W.none, s)
  | x :: args, seen, s =>
    Then (W.isinst x "str" s) R fun b s => if b then CheckGoSteps W funcname R args (seen ++ ["str"]) s else
    Then (W.isinst x "bytes" s) R fun b s => if b then CheckGoSteps W funcname R args (seen ++ ["bytes"]) s else
    NotPathSteps W funcname x s R

theorem checkGo_iff (W : XWorld σ O) (funcname : O) (R : Out σ O O) : ∀ (args : List O) (seen : List String) (s : σ),
    CheckGoSteps W funcname R args seen s ↔ R = checkGo W funcname args (decide ("str" ∈ seen)) (decide ("bytes" ∈ seen)) s
  | [], seen, s => by
    by_cases h1 : "str" ∈ seen <;> by_cases h2 : "bytes" ∈ seen <;> simp [CheckGoSteps, checkGo, h1, h2, pure_run, raise_run]
  | x :: args, seen, s => by
    rw [← then_last (checkGo W funcname (x :: args) _ _ s) R]
    have e : ("() argument must be str, bytes, or " ++ "os.PathLike object, not ") = "() argument must be str, bytes, or os.PathLike object, not " := by
      decide +kernel
    simp only [CheckGoSteps, checkGo, then_bind, then_ite, NotPathSteps, notPathP, then_raise, e]
    simp only [then_last, checkGo_iff W funcname R args, List.mem_append, List.mem_singleton, or_true, decide_true, String.reduceEq, or_false]
end

def CheckSteps : Steps Named := fun W a s R => CheckGoSteps W a.1 R a.2 [] s

theorem check_exact : Exact CheckSteps checkP := Fixes.exact fun σ O W a s R => by
  simpa [CheckSteps, checkP] using checkGo_iff W a.1 R a.2 [] s

/-! ### `ALL_BUT_LAST.__reduce__` and `ALLOW_MISSING.__reduce__`, :211-212, :219-220 -/

/-- `return self.__class__.__name__`. -/
def reduceP : Fn One := fun W self => do
  let c ← W.getattr self "__class__"
  W.getattr c "__name__"

def ReduceSteps : Steps One := fun W self s R => Then (W.getattr self "__class__" s) R fun c s => R = W.getattr c "__name__" s

theorem reduce_exact : Exact ReduceSteps reduceP := Fixes.exact fun σ O W a s R => by
  rw [← then_last (reduceP W a s) R]
  simp only [reduceP, ReduceSteps, then_bind]
  simp only [then_last]

end PyLean.TextLibs.Gp
