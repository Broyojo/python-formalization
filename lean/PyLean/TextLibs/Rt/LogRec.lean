import PyLean.TextLibs.Rt.Time
import PyLean.Binary64.Model

/-! `LogRecord.__init__` on actual values -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)
open PyLean.Binary64 (F64)

/-- What `__init__` reads: the clock in nanoseconds, the start of the module, the level names, the four flags of the module, and the names and numbers of the thread, the process (None without `multiprocessing`) and the task (None without `asyncio`), or an exception -/
structure RecW where
  ct : Nat
  start : Int
  level : V → V
  threads : Bool
  multi : Bool
  procs : Bool
  tasks : Bool
  ident : V
  tname : V
  pname : Option (Except V V)
  getpid : Bool
  pid : V
  task : Option (Except V V)
/-- The double of a value as a fraction -/
def flV (x : F64) : V := flo x.toRat.num x.toRat.den
/-- `a / b` for an int `a` and the float `b`, a whole number: `a` is rounded to a double, and then the quotient -/
def quoF (a b : Int) : F64 := F64.div (F64.ofInt a) (F64.ofInt b)
/-- The place of the last dot, if something else than dots is before it -/
def stemOf (r : T) : T := match r.reverse.dropWhile (· != 46) with | _ :: m => (if (m.any (· != 46)) = true then m.reverse else r) | [] => r
def recT (w : RecW) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "time.time_ns()", [] => some (pure (.int w.ct))
  | "_[_]", [.tup l, .int 0] => some (match l with | x :: _ => pure x | [] => raise (bad "IndexError" (cs "tuple index out of range")))
  | "getLevelName(_)", [l] => some (pure (w.level l))
  | "os.path.basename(_)", [.str t] => some (pure (.str (baseName t)))
  | "os.path.basename(_)", [.none] => some (raise (.exc "TypeError" []))
  | "os.path.basename(_)", [.int _] => some (raise (.exc "TypeError" []))
  | "os.path.splitext(_)", [.str t] => some (pure (.tup [.str (stemOf t), .str (t.drop (stemOf t).length)]))
  | "_ / _", [.int a, .name "1e9"] => some (pure (flV (quoF a 1000000000)))
  | "_ / _", [.int a, .name "1e6"] => some (pure (flV (quoF a 1000000)))
  | "_ % _", [.int a, .int b] => some (pure (.int (a % b)))
  | "_ // _", [.int a, .int b] => some (pure (.int (a / b)))
  | "_ + _", [.int a, .clo "float" [.int 0, .int 1]] => some (pure (flo a 1))
  | "int(_)", [.clo "float" [.int n, .int d]] => some (pure (.int (n.tdiv d)))
  | "logThreads", [] => some (pure (.bool w.threads))
  | "logMultiprocessing", [] => some (pure (.bool w.multi))
  | "logProcesses", [] => some (pure (.bool w.procs))
  | "logAsyncioTasks", [] => some (pure (.bool w.tasks))
  | "threading.get_ident()", [] => some (pure w.ident)
  | "threading.current_thread()", [] => some (pure (.name "thread"))
  | "sys.modules.get(_)", [.str t] => some (pure (if t = cs "asyncio" then (if w.task.isSome = true then .name "asyncio" else .none) else (if w.pname.isSome = true then .name "multiprocessing" else .none)))
  | "_.current_process()", [_] => some (match w.pname with | some (.error e) => raise e | _ => pure (.name "process"))
  | "_.current_task()", [_] => some (match w.task with | some (.error e) => raise e | _ => pure (.name "task"))
  | "_.get_name()", [_] => some (match w.task with | some (.ok v) => pure v | _ => unmodelled)
  | "os.getpid()", [] => some (pure w.pid)
  | _, _ => none
rtable recT
def recB (w : RecW) (n : String) (a : List V) : Option Bool := match n, a with
  | "isinstance(_, collections.abc.Mapping)", [v] => some (match v with | .dct _ => true | _ => false)
  | "hasattr(os, 'getpid')", [] => some w.getpid
  | "_ == _", [.clo "float" [.int n, .int d], .name "999.0"] => some (n == 999 * d)
  | _, _ => none
rtable recB
def recA (w : RecW) (n : String) (v : V) : Mv V := match v with
  | .name "thread" => pure w.tname
  | .name "process" => (match w.pname with | some (.ok v) => pure v | _ => unmodelled)
  | v => attrV n v
abbrev Wrec (w : RecW) : World St V := vX (also (recT w) base) (alsoT (recB w) cmps) [("_startTime", .int w.start), ("0.0", .clo "float" [.int 0, .int 1])] numV (recA w)
/-- `m` is the name `r` without its extension: the last dot and what is behind it, if something else than dots is before it -/
def Stem (r m : T) : Prop := (∃ e, r = m ++ 46 :: e ∧ 46 ∉ e ∧ ∃ c ∈ m, c ≠ 46) ∨ m = r ∧ ¬∃ m' e, r = m' ++ 46 :: e ∧ 46 ∉ e ∧ ∃ c ∈ m', c ≠ 46
/-- The value that a method gives, or `d` without the module or for an exception -/
def orD (d : V) : Option (Except V V) → V | some (.ok v) => v | _ => d
/-- Whole milliseconds of a time in nanoseconds; 0 if there are 999 and the double of the time is in another second -/
def msOf (ct : Nat) : Nat := if ct / 1000000 % 1000 = 999 ∧ (quoF ct 1000000000).toRat.num.tdiv (quoF ct 1000000000).toRat.den ≠ (ct / 1000000000 : Nat) then 0 else ct / 1000000 % 1000
/-- `LogRecord(name, level, pathname, lineno, msg, args, exc_info, func, sinfo)`: the attributes of these names have the arguments, `levelno` and `levelname` the level and its name; `exc_text` is None. If `args` is a tuple of one dict that is not empty, `args` is this dict. `filename` is what stands behind the last slash of the path, and `module` this name without its extension; for None or an int as the path, this itself and 'Unknown module'. `created` is the time in seconds, a double, and `msecs` the whole milliseconds of the time in nanoseconds, but 0 if they are 999 and `created` was rounded up into the next second; `relativeCreated` is the time since the start of the module in milliseconds. The attributes of thread, process and task have what the modules give, None if the flag of the module is false; `processName` is 'MainProcess' without `multiprocessing` or if it raises, and `taskName` None without `asyncio` or a task. No other attribute changes. -/
def RecordLaw (f : RecW → V × Lg.RecArgs V → Mv Unit) : Prop := ∀ (w : RecW) (s : St) (k : Nat) (a : Lg.RecArgs V), (a.args = .none ∨ ∃ l, a.args = .tup l) → (a.pathname = .none ∨ (∃ n, a.pathname = .int n) ∨ ∃ t, a.pathname = .str t) → (∀ e, w.pname = some (.error e) → isExcV "Exception" e = true) → (∀ e, w.task = some (.error e) → isExcV "Exception" e = true) →
  let r := f w (.obj k, a) s
  let h := r.2.heap k
  r.1 = .ok () ∧ h "name" = some a.name ∧ h "msg" = some a.msg ∧ h "levelno" = some a.level ∧ h "levelname" = some (w.level a.level) ∧ h "pathname" = some a.pathname ∧ h "lineno" = some a.lineno ∧ h "exc_info" = some a.excInfo ∧ h "exc_text" = some .none ∧
  h "stack_info" = some (a.sinfo.getD .none) ∧ h "funcName" = some (a.func.getD .none) ∧ (∀ d, a.args = .tup [.dct d] → d ≠ [] → h "args" = some (.dct d)) ∧ ((¬∃ d, a.args = .tup [.dct d] ∧ d ≠ []) → h "args" = some a.args) ∧
  (∀ x y, a.pathname = .str (x ++ y) → (x = [] ∨ x.getLast? = some 47) → 47 ∉ y → h "filename" = some (.str y) ∧ ∃ m, Stem y m ∧ h "module" = some (.str m)) ∧ ((a.pathname = .none ∨ ∃ n, a.pathname = .int n) → h "filename" = some a.pathname ∧ h "module" = some (.str (cs "Unknown module"))) ∧
  h "created" = some (flV (quoF w.ct 1000000000)) ∧ h "msecs" = some (flo (msOf w.ct) 1) ∧ h "relativeCreated" = some (flV (quoF (w.ct - w.start) 1000000)) ∧
  h "thread" = some (if w.threads = true then w.ident else .none) ∧ h "threadName" = some (if w.threads = true then w.tname else .none) ∧ h "processName" = some (if w.multi = true then orD (.str (cs "MainProcess")) w.pname else .none) ∧
  h "process" = some (if w.procs = true ∧ w.getpid = true then w.pid else .none) ∧ h "taskName" = some (if w.tasks = true then orD .none w.task else .none) ∧
  ∀ j b, ¬(j = k ∧ b ∈ ["name", "msg", "args", "levelname", "levelno", "pathname", "filename", "module", "exc_info", "exc_text", "stack_info", "lineno", "funcName", "created", "msecs", "relativeCreated", "thread", "threadName", "processName", "process", "taskName"]) → r.2.heap j b = s.heap j b
def RecordReal : Prop := RecordLaw fun w => Lg.recordInit (Wrec w)
theorem tryX_run' {α : Type} (m : Mv α) (h : V → Option (Mv α)) (s : St) : tryX m h s = match m s with | (.error e, s) => (match h e with | some k => k s | none => (.error e, s)) | (.ok a, s) => (.ok a, s) := by
  unfold tryX; rcases m s with ⟨e | _, _⟩
  · dsimp only; cases h e <;> rfl
  · rfl
/-- The `args` that the record gets -/
def argsOf : V → V | .tup [.dct (x :: l)] => .dct (x :: l) | v => v
theorem args_run (w : RecW) (v : V) (s : St) (h : v = .none ∨ ∃ l, v = .tup l) : Lg.oneMap (Wrec w) v s = (.ok (argsOf v), s) := by
  rcases h with rfl | ⟨l, rfl⟩
  · unfold Lg.oneMap Lg.andM; vrun []; rfl
  · match l with
    | [] => rfl
    | [v] =>
      cases v with
      | dct d => cases d <;> rfl
      | _ => rfl
    | a :: b :: l =>
      have : ((l.length : Int) + 1 + 1 == 1) = false := by simp; omega
      unfold Lg.oneMap Lg.andM; vrun [List.isEmpty_cons, List.length_cons, Int.natCast_add, Int.natCast_one, this]
      cases a with | dct d => cases d <;> rfl | _ => rfl
def fileOf : V → V × V | .str t => (.str (baseName t), .str (stemOf (baseName t))) | v => (v, .str (cs "Unknown module"))
theorem file_run (w : RecW) (k : Nat) (v : V) (s : St) (hv : v = .none ∨ (∃ n, v = .int n) ∨ ∃ t, v = .str t) : Lg.recFile (Wrec w) (.obj k) v s = (.ok (), { s with heap := (s.heap.set k "filename" (fileOf v).1).set k "module" (fileOf v).2 }) := by
  unfold Lg.recFile
  rcases hv with rfl | ⟨n, rfl⟩ | ⟨t, rfl⟩ <;> vrun [tryX_run', recA, fileOf] <;> rfl
theorem time_run (w : RecW) (k : Nat) (s : St) : Lg.recTime (Wrec w) (.obj k) (.int w.ct) s = (.ok (), { s with heap := ((s.heap.set k "created" (flV (quoF w.ct 1000000000))).set k "msecs" (flo (msOf w.ct) 1)).set k "relativeCreated" (flV (quoF (w.ct - w.start) 1000000)) }) := by
  have ms : ((w.ct : Int) % 1000000000) / 1000000 = ((w.ct / 1000000 % 1000 : Nat) : Int) := by omega
  have q : ((w.ct : Int) / 1000000000) = ((w.ct / 1000000000 : Nat) : Int) := by omega
  unfold Lg.recTime Lg.andM
  by_cases h : w.ct / 1000000 % 1000 = 999
  · by_cases h' : (quoF w.ct 1000000000).toRat.num.tdiv (quoF w.ct 1000000000).toRat.den = ((w.ct / 1000000000 : Nat) : Int)
    · have m : msOf w.ct = 999 := by unfold msOf; rw [if_neg (by rw [h']; simp), h]
      vrun [recA, flV, flo, ms, h, q, h', m, bne_self_eq_false]
      rfl
    · have m : msOf w.ct = 0 := by unfold msOf; rw [if_pos ⟨h, h'⟩]
      have b : ((quoF w.ct 1000000000).toRat.num.tdiv (quoF w.ct 1000000000).toRat.den != ((w.ct / 1000000000 : Nat) : Int)) = true := by simpa using h'
      vrun [recA, flV, flo, ms, h, q, b, m]
      rw [if_pos (show (((999 : Nat) : Int) == 999 * 1) = true from rfl)]
      simp only [if_true, set_set]
      rfl
  · have m : msOf w.ct = w.ct / 1000000 % 1000 := by unfold msOf; rw [if_neg (fun x => h x.1)]
    have b : (((w.ct / 1000000 % 1000 : Nat) : Int) == 999 * 1) = false := by simp; omega
    vrun [recA, flV, flo, ms, q, b, m]
theorem thread_run (w : RecW) (k : Nat) (s : St) : Lg.recThread (Wrec w) (.obj k) s = (.ok (), { s with heap := (s.heap.set k "thread" (if w.threads = true then w.ident else .none)).set k "threadName" (if w.threads = true then w.tname else .none) }) := by
  unfold Lg.recThread Lg.nowIs Lg.now
  cases h : w.threads <;> vrun [h, recA] <;> rfl
theorem process_run (w : RecW) (k : Nat) (s : St) (he : ∀ e, w.pname = some (.error e) → isExcV "Exception" e = true) : Lg.recProcess (Wrec w) (.obj k) s = (.ok (), { s with heap := (s.heap.set k "processName" (if w.multi = true then orD (.str (cs "MainProcess")) w.pname else .none)).set k "process" (if w.procs = true ∧ w.getpid = true then w.pid else .none) }) := by
  unfold Lg.recProcess Lg.nowIs Lg.now Lg.andM on
  have mp : (cs "multiprocessing" = cs "asyncio") = False := eq_false (by decide)
  cases a : w.multi <;> cases b : w.procs <;> cases c : w.getpid <;> rcases d : w.pname with _ | (x | x)
  all_goals (try have he := he _ d)
  all_goals (vrun [a, b, c, d, mp, tryX_run', recA, orD, Option.isSome_some, Option.isSome_none])
  all_goals (first | done | (simp only [set_set]; done) | (simp only [he, if_true]; rfl) | rfl)
theorem task_run (w : RecW) (k : Nat) (s : St) (he : ∀ e, w.task = some (.error e) → isExcV "Exception" e = true) : Lg.recTask (Wrec w) (.obj k) s = (.ok (), { s with heap := s.heap.set k "taskName" (if w.tasks = true then orD .none w.task else .none) }) := by
  unfold Lg.recTask Lg.nowIs Lg.now on
  cases a : w.tasks <;> rcases d : w.task with _ | (x | x)
  all_goals (try have he := he _ d)
  all_goals (vrun [a, d, show ∀ s, truthM (.name "asyncio") s = (.ok true, s) from fun _ => rfl, tryX_run', recA, orD, Option.isSome_some, Option.isSome_none])
  all_goals (first | done | (simp only [set_set]; done) | (simp only [he, if_true]; rfl) | rfl)
theorem last_dot (m e : T) (h : 46 ∉ e) : (m ++ 46 :: e).reverse.dropWhile (· != 46) = 46 :: m.reverse := by
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.dropWhile_append_of_pos (by intro c hc; simp at hc ⊢; rintro rfl; exact h hc)]
  rfl
theorem stem_is (r : T) : Stem r (stemOf r) := by
  have cut := List.takeWhile_append_dropWhile (p := (· != 46)) (l := r.reverse)
  unfold stemOf
  cases h : r.reverse.dropWhile (· != 46) with
  | nil =>
    refine .inr ⟨rfl, ?_⟩
    rintro ⟨m, e, rfl, he, _⟩
    rw [last_dot m e he] at h; cases h
  | cons c m =>
    dsimp only
    have hc : c = 46 := by
      have := List.head?_dropWhile_not (· != 46) r.reverse
      rw [h] at this; simpa using this
    subst hc
    have hr : r = m.reverse ++ 46 :: (r.reverse.takeWhile (· != 46)).reverse := by
      have := congrArg List.reverse cut
      rw [h, List.reverse_reverse, List.reverse_append, List.reverse_cons, List.append_assoc] at this
      exact this.symm
    have he : 46 ∉ (r.reverse.takeWhile (· != 46)).reverse := by
      intro x; have := List.all_eq_true.1 (List.all_takeWhile (p := (· != 46)) (l := r.reverse)) 46 (List.mem_reverse.1 x); simp at this
    by_cases a : (m.any (· != 46)) = true
    · rw [if_pos a]
      obtain ⟨x, h1, h2⟩ := List.any_eq_true.1 a
      exact .inl ⟨_, hr, he, x, List.mem_reverse.2 h1, by simpa using h2⟩
    · rw [if_neg a]
      refine .inr ⟨rfl, ?_⟩
      rintro ⟨m', e', q, he', x, h1, h2⟩
      rw [q, last_dot m' e' he'] at h
      obtain rfl := (List.cons.inj h).2
      exact a (List.any_eq_true.2 ⟨x, List.mem_reverse.2 h1, by simpa using h2⟩)
/-- A name has only one such stem. -/
theorem stem_one {r m m' : T} (h : Stem r m) (h' : Stem r m') : m = m' := by
  rcases h with ⟨e, a, b, c⟩ | ⟨a, b⟩ <;> rcases h' with ⟨e', a', b', c'⟩ | ⟨a', b'⟩
  · have := last_dot m e b; rw [← a, a', last_dot m' e' b'] at this
    simpa using (List.cons.inj this).2.symm
  · exact absurd ⟨m, e, a, b, c⟩ b'
  · exact absurd ⟨m', e', a', b', c'⟩ b
  · rw [a, a']
theorem base_of (x y : T) (h : x = [] ∨ x.getLast? = some 47) (hy : 47 ∉ y) : baseName (x ++ y) = y := by
  unfold baseName
  rw [List.reverse_append, List.takeWhile_append_of_pos (by intro c hc; simp at hc ⊢; rintro rfl; exact hy hc)]
  have : x.reverse.takeWhile (· != 47) = [] := by
    rcases h with rfl | h
    · rfl
    · obtain ⟨z, rfl⟩ := List.getLast?_eq_some_iff.1 h; simp
  rw [this]; simp
theorem recordReal_proven : RecordReal := by
  intro w s k a ha hp h1 h2
  dsimp only
  have e : Lg.recordInit (Wrec w) (.obj k, a) s = (.ok (), { s with heap := (((((((((((((((((((((s.heap.set k "name" a.name).set k "msg" a.msg).set k "args" (argsOf a.args)).set k "levelname" (w.level a.level)).set k "levelno" a.level).set k "pathname" a.pathname).set k "filename" (fileOf a.pathname).1).set k "module" (fileOf a.pathname).2).set k "exc_info" a.excInfo).set k "exc_text" .none).set k "stack_info" (a.sinfo.getD .none)).set k "lineno" a.lineno).set k "funcName" (a.func.getD .none)).set k "created" (flV (quoF w.ct 1000000000))).set k "msecs" (flo (msOf w.ct) 1)).set k "relativeCreated" (flV (quoF (w.ct - w.start) 1000000))).set k "thread" (if w.threads = true then w.ident else .none)).set k "threadName" (if w.threads = true then w.tname else .none)).set k "processName" (if w.multi = true then orD (.str (cs "MainProcess")) w.pname else .none)).set k "process" (if w.procs = true ∧ w.getpid = true then w.pid else .none)).set k "taskName" (if w.tasks = true then orD .none w.task else .none)) }) := by
    unfold Lg.recordInit
    vrun [args_run w _ _ ha, file_run w _ _ _ hp, time_run, thread_run, process_run w _ _ h1, task_run w _ _ h2]
  rw [e]
  dsimp only
  refine ⟨rfl, ?_⟩
  simp only [set_get, String.reduceEq, and_false, true_and, if_false, if_true, Option.some.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd hn; rw [hd]; cases d with | nil => exact absurd rfl hn | cons => rfl
  · intro hn
    rcases ha with h | ⟨l, h⟩ <;> rw [h]
    · rfl
    · match l, h with
      | [], _ => rfl
      | [v], h =>
        cases v with
        | dct d => cases d with | nil => rfl | cons x y => exact absurd ⟨_, h, by simp⟩ hn
        | _ => rfl
      | x :: _ :: _, _ => cases x with | dct d => cases d <;> rfl | _ => rfl
  · intro x y hp hx hy
    rw [hp]; unfold fileOf; dsimp only; rw [base_of x y hx hy]
    exact ⟨rfl, _, stem_is y, rfl⟩
  · intro hp; rcases hp with h | ⟨n, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl⟩
  · intro j b h
    have h' : ∀ x ∈ ["name", "msg", "args", "levelname", "levelno", "pathname", "filename", "module", "exc_info", "exc_text", "stack_info", "lineno", "funcName", "created", "msecs", "relativeCreated", "thread", "threadName", "processName", "process", "taskName"], ¬(j = k ∧ b = x) := by
      rintro x hx ⟨rfl, rfl⟩; exact h ⟨rfl, hx⟩
    repeat rw [if_neg (h' _ (by simp))]
end PyLean.TextLibs.Rt
