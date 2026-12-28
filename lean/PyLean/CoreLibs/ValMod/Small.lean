import PyLean.CoreLibs.ValMod.Rich
import PyLean.CoreLibs.SubprocMod.Run
import PyLean.CoreLibs.SubprocMod.Popen
import PyLean.CoreLibs.SubprocMod.Flags
import PyLean.CoreLibs.ThreadMod.Whole
import PyLean.CoreLibs.FutMod.Pool

/-! Small functions of subprocess, threading and concurrent.futures on actual values -/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.SubprocMod
open PyLean.CoreLibs.ThreadMod
open PyLean.CoreLibs.FutMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-- `t.replace(old, new)` for a text `old` that is not empty: from the left, and what is put in is not looked at again. `n` is more than the length of `t`. -/
def replN (old new : T) : Nat → T → T
  | 0, t => t
  | _ + 1, [] => []
  | n + 1, c :: r => if old.isPrefixOf (c :: r) then new ++ replN old new n ((c :: r).drop old.length) else c :: replN old new n r
def repl (old new t : T) : T := replN old new (t.length + 1) t
def showI (n : Int) : T := cs (toString n)
/-- `form.format(v)` for a form that ends with `{!r}` -/
def form1 (f r : T) : T := f.take (f.length - 4) ++ r
def textsV : List V → Option (List T)
  | [] => some []
  | .str t :: l => (textsV l).map (t :: ·)
  | _ => none
/-- What the process and its modules say: the optimisation, the CPUs, what the command has written, the decoding -/
structure Env where
  opt : Int := 0
  cpus : Option Int := none
  out : Except (T × Int) T := .ok []
  dec : T → V → V → Except V T := fun _ _ _ => .ok []
  sig : Int → Option String := fun _ => none
  rp : V → T := fun _ => []
  counter : Int := 0
section
variable (E : Env)
def smallT (n : String) (a : List V) : Option M1 := match n, a with
  | "_.decode(_, _)", [.byt b, e, r] => some (match E.dec b e r with | .ok t => pure (.str t) | .error x => raise x)
  | "_.replace(_, _)", [.str t, .str x, .str y] => some (pure (.str (repl x y t)))
  | "sys.flags.optimize", [] => some (pure (.int E.opt))
  | "_ * _", [.str t, .int n] => some (pure (.str (List.replicate n.toNat t).flatten))
  | "check_output(_, shell=_, text=_, stderr=_, encoding=_, errors=_)", _ => some (match E.out with | .ok t => pure (.str t) | .error (t, k) => raise (.exc "CalledProcessError" [.str t, .int k]))
  | "os.process_cpu_count()", [] => some (pure (match E.cpus with | some n => .int n | none => .none))
  | "min(_, _)", [.int a, .int b] => some (pure (.int (if b < a then b else a)))
  | "signal.Signals(_)", [.int n] => some (match E.sig n with | some s => pure (.obj "Signals" [("name", .str (cs s)), ("value", .int n)]) | none => raise (.exc "ValueError" [.str (E.rp (.int n) ++ cs " is not a valid Signals")]))
  | "_.format(_)", [.str f, v] => some (pure (.str (form1 f (E.rp v))))
  | "_.format(_, _)", [.str _, .str a, .str b] => some (pure (.str (a ++ cs "(" ++ b ++ cs ")")))
  | "_.join(_)", [.str s, .lst l] => some (match textsV l with | some l => pure (.str (TextLibs.Url.joinWith s l)) | none => unmodelled)
  | "type(_)", [.obj c _] => some (pure (.obj "type" [("__name__", .str (cs c))]))
  | "type(_)", [.name "self"] => some (pure (.name "cls"))
  | "_.prepare_context(_, _, **_)", _ => some (pure (.tup [.name "create", .name "resolve"]))
  | "queue.SimpleQueue()", [] => some (pure (.name "queue"))
  | "threading.Semaphore(_)", [_] => some (pure (.name "semaphore"))
  | "threading.Lock()", [] => some (pure (.name "lock"))
  | "set()", [] => some (pure (.lst []))
  | "_._counter()", [_] => some (pure (.int E.counter))
  | "_active_limbo_lock", [] => some (pure (.name "lock"))
  | "_.__enter__()", [_] => some (pure .none)
  | "_.__exit__(_)", [_, _] => some (pure .none)
  | "_active.values()", [] => some (do let d ← attrI "_active" (.name "self"); match d with | .dct l => pure (.lst (l.map Prod.snd)) | _ => unmodelled)
  | "_limbo.values()", [] => some (do let d ← attrI "_limbo" (.name "self"); match d with | .dct l => pure (.lst (l.map Prod.snd)) | _ => unmodelled)
  | "list(_)", [.lst l] => some (pure (.lst l))
  | "_ + _", [.lst a, .lst b] => some (pure (.lst (a ++ b)))
  | _, _ => none
table smallT
def testT (n : String) (a : List V) : Option Bool := match n, a with
  | "isinstance(_, int)", [.int _] => some true
  | "isinstance(_, int)", [_] => some false
  | _, _ => none
table testT
def textOf : V → T
  | .str t => t
  | .int n => showI n
  | .none => cs "None"
  | v => E.rp v
def reprOf : V → T
  | .obj "Signals" [(_, .str s), (_, .int n)] => cs "<Signals." ++ s ++ cs ": " ++ showI n ++ cs ">"
  | v => E.rp v
def lenE (n : String) (a : List V) : Option (M St V Int) := match n, a with
  | "len(_)", [.name m] => some (do let d ← attrI m (.name "self"); match d with | .dct l => pure l.length | _ => unmodelled)
  | _, _ => none
table lenE
def errAt (n : String) (v : V) : Option M1 := match n, v with
  | "output", .exc "CalledProcessError" [t, _] => some (pure t)
  | "returncode", .exc "CalledProcessError" [_, k] => some (pure k)
  | _, _ => none
table errAt
def smallE : Ext := { tx := fun v => pure (textOf E v), rp := fun v => pure (reprOf E v), nm := lenE, at' := errAt }
@[vrun] theorem smallE_tx (v : V) : (smallE E).tx v = pure (textOf E v) := rfl
@[vrun] theorem smallE_rp (v : V) : (smallE E).rp v = pure (reprOf E v) := rfl
@[vrun] theorem smallE_nm (n : String) (a : List V) : (smallE E).nm n a = lenE n a := rfl
@[vrun] theorem smallE_at (n : String) (a : V) : (smallE E).at' n a = errAt n a := rfl
@[vrun] theorem smallE_tr (a : V) : (smallE E).tr a = none := rfl
abbrev Wsm : World St V := vX (also (smallT E) txt) (alsoT testT cmps) [] (smallE E)

/-! ### Specifications -/

/-- Universal newlines, in one pass: CR LF, CR and LF are each one LF. -/
def oneNl : T → T
  | 13 :: 10 :: r => 10 :: oneNl r
  | 13 :: r => 10 :: oneNl r
  | c :: r => c :: oneNl r
  | [] => []
def stepC (k : Nat) : T → T
  | 13 :: 10 :: r => 10 :: replN [13, 10] [10] k r
  | c :: r => c :: replN [13, 10] [10] k r
  | [] => []
theorem crlf_step (n : Nat) : ∀ t : T, t.length < n → replN [13, 10] [10] n t = stepC (n - 1) t := by
  intro t hn
  match n, t with
  | n + 1, [] => rfl
  | n + 1, [c] => by_cases h : c = 13 <;> simp [replN, List.isPrefixOf, stepC]
  | n + 1, c :: d :: r =>
    by_cases h : c = 13
    · subst h
      by_cases h2 : d = 10
      · subst h2; simp [replN, List.isPrefixOf, stepC]
      · have h4 : List.isPrefixOf [13, 10] (13 :: d :: r) = false := by simp [List.isPrefixOf, Ne.symm h2]
        rw [replN, h4]; simp [h2, stepC]
    · have h4 : List.isPrefixOf [13, 10] (c :: d :: r) = false := by simp [List.isPrefixOf, Ne.symm h]
      rw [replN, h4]; simp [h, stepC]
theorem repl_crlf (n : Nat) : ∀ t : T, t.length < n → ∀ m, (replN [13, 10] [10] n t).length < m → replN [13] [10] m (replN [13, 10] [10] n t) = oneNl t := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro t hn m hm
    rw [crlf_step n t hn] at hm ⊢
    match t with
    | [] => cases m <;> rfl
    | 13 :: 10 :: r =>
      rw [show stepC (n - 1) (13 :: 10 :: r) = 10 :: replN [13, 10] [10] (n - 1) r from rfl] at hm ⊢
      simp only [List.length_cons] at hn hm
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have := ih (n - 1) (by omega) r (by omega) m (by simpa using hm)
      simp [replN, List.isPrefixOf, this, oneNl]
    | c :: r =>
      simp only [List.length_cons] at hn
      by_cases h : ∃ q, c = 13 ∧ r = 10 :: q
      · obtain ⟨q, rfl, rfl⟩ := h
        rw [show stepC (n - 1) (13 :: 10 :: q) = 10 :: replN [13, 10] [10] (n - 1) q from rfl] at hm ⊢
        simp only [List.length_cons] at hn hm
        obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have := ih (n - 1) (by omega) q (by omega) m (by simpa using hm)
        simp [replN, List.isPrefixOf, this, oneNl]
      · have e : stepC (n - 1) (c :: r) = c :: replN [13, 10] [10] (n - 1) r := by
          unfold stepC
          split
          · rename_i q e; cases e; exact absurd ⟨_, rfl, rfl⟩ h
          · rename_i e; cases e; rfl
          · rename_i e; cases e
        rw [e] at hm ⊢
        simp only [List.length_cons] at hm
        obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have := ih (n - 1) (by omega) r (by omega) m (by omega)
        by_cases h2 : c = 13
        · subst h2
          have h3 : oneNl (13 :: r) = 10 :: oneNl r := by
            rw [oneNl]; intro q e; exact h ⟨q, rfl, e⟩
          rw [h3, ← this]; simp [replN, List.isPrefixOf]
        · have h3 : oneNl (c :: r) = c :: oneNl r := by
            rw [oneNl] <;> · intros; simp_all
          rw [h3, ← this]; simp [replN, List.isPrefixOf, Ne.symm h2]
theorem translate_v (s : St) (b : T) (e r : V) : translate (Wsm E) (.byt b, e, r) s = match E.dec b e r with | .ok t => (.ok (.str (oneNl t)), s) | .error x => (.error x, s) := by
  unfold translate
  cases h : E.dec b e r with
  | error x => run [h]
  | ok t =>
    run [h, show cs "\r\n" = [13, 10] from rfl, show cs "\n" = [10] from rfl, show cs "\r" = [13] from rfl]
    rw [show repl [13] [10] (repl [13, 10] [10] t) = oneNl t from repl_crlf _ _ (Nat.lt_succ_self _) _ (Nat.lt_succ_self _)]
/-- -O as often as the flag says -/
theorem optim_v (s : St) : optimArgs (Wsm E) () s = (.ok (.lst (if E.opt ≤ 0 then [] else [.str (45 :: List.replicate E.opt.toNat 79)])), s) := by
  unfold optimArgs
  run []
  by_cases h : E.opt ≤ 0
  · have : ¬(0 < E.opt) := by omega
    simp [h, this, pure_run]
  · have h2 : 0 < E.opt := by omega
    have h3 : ∀ n, (List.replicate n (cs "O")).flatten = List.replicate n 79 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih]; rfl
    run [h2, h, h3]
    rfl
/-- `t` without one line feed at its end -/
def noLf (t : T) : T := if t.getLast? = some 10 then t.dropLast else t
def outCode : Except (T × Int) T → T × Int | .ok t => (t, 0) | .error p => p
theorem last_run (t : T) (s : St) : (if (t.drop (bound t.length (-1)) == cs "\n") = false then (.ok (.tup [k, .str t]), s) else (.ok (.tup [k, .str (t.take (bound t.length (-1)))]), s) : Except V V × St) = (.ok (.tup [k, .str (noLf t)]), s) := by
  have hb : bound t.length (-1) = t.length - 1 := by unfold bound; simp; omega
  rw [hb]
  unfold noLf
  rcases List.eq_nil_or_concat t with rfl | ⟨a, c, rfl⟩
  · rfl
  · by_cases h : c = 10 <;> simp [h, show cs "\n" = [10] from rfl, List.dropLast_eq_take]
theorem getStatus_v (s : St) (c : V) (e r : Option V) : getStatusOutput (Wsm E) (c, e, r) s = (.ok (.tup [.int (outCode E.out).2, .str (noLf (outCode E.out).1)]), s) := by
  unfold getStatusOutput shellCheck
  cases h : E.out with
  | ok t => run2 [tryX_run, on, h]; exact last_run t s
  | error p => obtain ⟨t, k⟩ := p; run2 [tryX_run, on, h, isExcV, beq_self_eq_true, Bool.true_or]; exact last_run t s
def getFns (n : String) (a : List V) : Option M1 := match n, a with
  | "getstatusoutput(_, encoding=_, errors=_)", [c, e, r] => some (getStatusOutput (Wsm E) (c, some e, some r))
  | "_translate_newlines(_, _, _)", [a, b, c] => some (translate (Wsm E) (a, b, c))
  | _, _ => none
table getFns
abbrev Wsm2 : World St V := vX (also (getFns E) txt) cmps [] {}
theorem second (a b : V) : (itemV (.tup [a, b]) 1 : M1) = pure b := rfl
theorem getOutput_v (s : St) (c : V) (e r : Option V) : getOutput (Wsm2 E) (c, e, r) s = (.ok (.str (noLf (outCode E.out).1)), s) := by
  unfold getOutput
  run [getStatus_v, ↓second]
theorem popenTranslate_v (s : St) (p : V) (b : T) (e r : V) : popenTranslate (Wsm2 E) (p, .byt b, e, r) s = match E.dec b e r with | .ok t => (.ok (.str (oneNl t)), s) | .error x => (.error x, s) := by
  unfold popenTranslate
  run [translate_v]

/-! ### Texts -/

/-- The text of a CalledProcessError; `c` is the command. -/
def errText (c : V) (n : Int) : T :=
  if n < 0 then cs "Command '" ++ textOf E c ++ cs "' died with " ++ (match E.sig (-n) with | some s => cs "<Signals." ++ cs s ++ cs ": " ++ showI (-n) ++ cs ">" | none => cs "unknown signal " ++ showI (-n)) ++ cs "."
  else cs "Command " ++ reprOf E c ++ cs " returned non-zero exit status " ++ showI n ++ cs "."
theorem errStr_v (s : St) (c : V) (n : Int) : errStr (Wsm E) (.obj "CalledProcessError" [("cmd", c), ("returncode", .int n)]) s = (.ok (.str (errText E c n)), s) := by
  unfold errStr isSignal errText
  by_cases h : n < 0
  · cases h2 : E.sig (-n) <;> run2 [tryX_run, on, h, h2, isExcV, textOf, reprOf, beq_self_eq_true, Bool.true_or, decide_true, ite_true] <;> simp [List.append_assoc]
    rfl
  · run2 [h, textOf, decide_false]
def optText (n : String) (v : V) : T := if isNoneV v then [] else cs ", " ++ cs n ++ cs "=" ++ E.rp v
theorem form_args (r : T) : form1 (cs "args={!r}") r = cs "args=" ++ r := rfl
theorem form_code (r : T) : form1 (cs "returncode={!r}") r = cs "returncode=" ++ r := rfl
theorem form_out (r : T) : form1 (cs "stdout={!r}") r = cs "stdout=" ++ r := rfl
theorem form_err (r : T) : form1 (cs "stderr={!r}") r = cs "stderr=" ++ r := rfl
theorem doneRepr_v (s : St) (a r o x : V) : doneRepr (Wsm E) (.obj "CompletedProcess" [("args", a), ("returncode", r), ("stdout", o), ("stderr", x)]) s =
    (.ok (.str (cs "CompletedProcess(args=" ++ E.rp a ++ cs ", returncode=" ++ E.rp r ++ optText E "stdout" o ++ optText E "stderr" x ++ cs ")")), s) := by
  unfold doneRepr oneMore optText
  run []
  cases h1 : isNoneV o <;> cases h2 : isNoneV x <;>
    run2 [h1, h2, textsV, TextLibs.Url.joinWith, List.append_nil, List.cons_append, List.nil_append, Option.map_some, form_args, form_code, form_out, form_err] <;>
    simp only [show cs "CompletedProcess(args=" = cs "CompletedProcess" ++ cs "(" ++ cs "args=" from rfl, show cs ", returncode=" = cs ", " ++ cs "returncode=" from rfl, show cs "stdout=" = cs "stdout" ++ cs "=" from rfl, show cs "stderr=" = cs "stderr" ++ cs "=" from rfl, List.append_assoc]
theorem popenRepr_v (s : St) (r a : V) : popenRepr (Wsm E) (.obj "Popen" [("__class__", .obj "type" [("__name__", .str (cs "Popen"))]), ("returncode", r), ("args", a)]) s =
    (.ok (let w := cs "<Popen: returncode: " ++ textOf E r ++ cs " args: " ++ reprOf E a ++ cs ">"; if w.length ≤ 80 then w else w.take 76 ++ cs "...>"), s) := by
  unfold popenRepr
  run []
  rw [show textOf E (.str (cs "Popen")) = cs "Popen" from rfl, show cs "<" ++ cs "Popen" ++ cs ": returncode: " = cs "<Popen: returncode: " from rfl]
  generalize cs "<Popen: returncode: " ++ textOf E r ++ cs " args: " ++ reprOf E a ++ cs ">" = w
  by_cases h : w.length ≤ 80
  · have : ¬w.length > 80 := by omega
    simp [h, this]
  · have : w.length > 80 := by omega
    simp [h, this]

/-! ### Threads and the pool -/

def threads (a l : List (V × V)) (cells : List (List V)) : St := ⟨[("_active", .dct a), ("_limbo", .dct l)], cells⟩
theorem withE_run {α : Type} (m : V) (body : V → M St V α) (s : St) : withE (Wsm E) m body s = body .none s := by
  have h : withE (Wsm E) m body s = SubprocMod.leaving (Wsm E) (body .none) (fun e => do_ (Wsm E) "_.__exit__(_)" [m, e]) s := rfl
  rw [h]
  unfold SubprocMod.leaving
  generalize body .none s = r
  rcases r with ⟨x | x, s'⟩ <;> rfl
theorem activeCount_v (a l : List (V × V)) (c : List (List V)) : activeCount (Wsm E) () (threads a l c) = (.ok (.int (a.length + l.length : Nat)), threads a l c) := by
  unfold activeCount threads
  run [withE_run]
  rfl
theorem enumInner_v (a l : List (V × V)) (c : List (List V)) : enumerateInner (Wsm E) () (threads a l c) = (.ok (.lst ((a ++ l).map Prod.snd)), threads a l c) := by
  unfold enumerateInner threads
  run [List.map_append]
theorem enumAll_v (a l : List (V × V)) (c : List (List V)) : enumerateAll (Wsm E) () (threads a l c) = (.ok (.lst ((a ++ l).map Prod.snd)), threads a l c) := by
  unfold enumerateAll threads
  run [withE_run, List.map_append]
/-- What the pool takes for its size: the argument, or 4 more than the CPUs, 1 if their number is not known, and 32 at most -/
def workers (w : Option Int) (cpus : Option Int) : Int := w.getD (min 32 ((match cpus with | some n => if n = 0 then 1 else n | none => 1) + 4))
def intO : Option Int → V | some n => .int n | none => .none
/-- The attributes that are set before the prefix of the names, the last one first -/
def poolAttrs (m : Int) (l : List (String × V)) : List (String × V) := ("_shutdown_lock", .name "lock") :: ("_shutdown", .bool false) :: ("_broken", .bool false) :: ("_threads", .lst []) :: ("_idle_semaphore", .name "semaphore") :: ("_work_queue", .name "queue") :: ("_max_workers", .int m) :: ("_resolve_work_item_task", .name "resolve") :: ("_create_worker_context", .name "create") :: l
set_option hygiene false in
local macro "pool_fin " m:term : tactic => `(tactic| (
  by_cases h : ($m : Int) ≤ 0
  · exact ⟨s, by simp [h, show min (32 : Int) 5 = 5 by decide], fun h2 => by omega⟩
  · refine ⟨⟨("_thread_name_prefix", .str (if p.getD [] = [] then cs "ThreadPoolExecutor-" ++ showI E.counter else p.getD [])) :: poolAttrs $m s.attrs, s.cells⟩, ?_, fun _ => ⟨by simp [look, poolAttrs, show min (32 : Int) 5 = 5 by decide], by simp [look]⟩⟩
    rw [show cs "" = [] from rfl]
    rcases p with _ | t
    · simp [h, truthV, textOf, poolAttrs, show min (32 : Int) 5 = 5 by decide]
    · cases t <;> simp [h, truthV, textOf, poolAttrs, show min (32 : Int) 5 = 5 by decide]))
theorem poolInit_v (s : St) (w : Option Int) (p : Option T) (i a k : Option V) : ∃ s', poolInit (Wsm E) (.name "self", some (intO w), p.map .str, i, a, k) s =
    (if workers w E.cpus ≤ 0 then (.error (.exc "ValueError" [.str (cs "max_workers must be greater than 0")]), s) else (.ok .none, s')) ∧
    (0 < workers w E.cpus → look "_max_workers" s'.attrs = some (.int (workers w E.cpus)) ∧ look "_thread_name_prefix" s'.attrs = some (.str (if p.getD [] = [] then cs "ThreadPoolExecutor-" ++ showI E.counter else p.getD []))) := by
  unfold poolInit workers
  cases w with
  | some n => run2 [intO, isNoneV]; pool_fin n
  | none =>
    cases hc : E.cpus with
    | none => run2 [intO, isNoneV, hc]; (rw [show min (32 : Int) (1 + 4) = 5 by decide]; pool_fin (5 : Int))
    | some k =>
      run2 [intO, isNoneV, hc]
      by_cases hk : k = 0
      · subst hk; run2 [bne_self_eq_false]; (rw [show min (32 : Int) (1 + 4) = 5 by decide]; pool_fin (5 : Int))
      · run2 [show (k != 0) = true by simp [hk], hk]
        rw [show min (32 : Int) (k + 4) = if k + 4 < 32 then k + 4 else 32 by split <;> omega]
        pool_fin (if k + 4 < 32 then k + 4 else 32)
end
end PyLean.CoreLibs.ValMod
