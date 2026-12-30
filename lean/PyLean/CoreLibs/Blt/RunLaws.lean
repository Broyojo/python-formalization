import PyLean.CoreLibs.Blt.Run

/-! The laws of eval(), exec(), compile(), __lazy_import__() and __build_class__(), Python/bltinmodule.c, CPython 3.15.2, and their proofs -/

namespace PyLean.CoreLibs.Blt

variable {O E S α β : Type}

/-! ### What eval, exec and compile share -/
/-- globals and locals: a globals that is there is taken, and is the locals too when these are None. Without one they come from the frame, or both from `__main__`; Kx is for C code with neither. -/
def Scope (N : Env O E S) (g l : O) (s : S) (y : Res E S β) (Kx : S → Prop) (K : O → O → S → Prop) : Prop :=
  let one := fun g s => (l ≠ N.none → K g l s) ∧ (l = N.none → K g g s)
  (g ≠ N.none → one g s) ∧ (g = N.none →
    (N.frame s = true → Ask (N.globals s) y fun g s => (l ≠ N.none → K g l s) ∧ (l = N.none → Ask (N.locals s) y fun l s => K g l s)) ∧
    (N.frame s = false → Ask (N.mainGlobals s) y fun r s => (r = none → Kx s) ∧ ∀ g, r = some g → one g s))
/-- The bytes of a source and the flags: a str in UTF-8, with the flag that a coding cookie does not count; bytes, bytearray and any other buffer as they are; no null byte -/
def Src (N : RunEnv O E S) (fn what : String) (x : O) (cf : Flags) (s : S) (y : Res E S β) (K : List Nat → Flags → S → Prop) : Prop :=
  let ok := fun t f s => (0 ∈ t → y = (.error (.new "SyntaxError" "source code string cannot contain null bytes"), s)) ∧ (0 ∉ t → K t f s)
  (∀ l, N.chars x = .str l → Ask (N.utf8b x s) y fun t s => ok t (cf ||| 0x800) s) ∧ (∀ t, N.chars x = .bytes t ∨ N.chars x = .bytearray t → ok t cf s) ∧
    (N.chars x = .other → Try (N.buffer x s) (fun _ s => y = (.error (.new "TypeError" s!"{fn}() arg 1 must be a {what} object"), s)) fun t s => ok t cf s)
/-- The flags with the `from __future__` ones of the code that calls -/
def inherit (N : RunEnv O E S) (cf : Flags) (s : S) : Flags := cf ||| ((N.frameFlags s).getD 0 &&& futureMask)

theorem withS_bind {f : S → L E S α} {k : α → L E S β} {s y} : Gives (withS f >>= k) s y ↔ Gives (f s >>= k) s y := Iff.rfl
theorem scope_law {N : Env O E S} [DecidableEq O] {c m} {g l : O} {s} {y : Res E S β} {K : O → O → S → Prop} {k : O × O → L E S β} (h : ∀ g l s, K g l s ↔ Gives (k (g, l)) s y) :
    Scope N g l s y (fun s => y = (.error (.new c m), s)) K ↔ Gives (scopeOf N (fail c m) g l >>= k) s y := by
  unfold Scope scopeOf; dsimp only
  have one : ∀ (g : O) s, ((l ≠ N.none → K g l s) ∧ (l = N.none → K g g s)) ↔ Gives (((if l ≠ N.none then pure l else if false = true then op N.locals else pure g) : L E S O) >>= fun l => (pure (g, l) : L E S (O × O)) >>= k) s y := fun g s => by
    by_cases e : l = N.none
    · rw [ite_eq_right (by simp [e]), ite_eq_right (by simp), pure_bind_iff, pure_bind_iff, ← h]; simp [e]
    · rw [ite_eq_left e, pure_bind_iff, pure_bind_iff, ← h]; simp [e]
  rw [bind_bind]
  by_cases e : g = N.none
  · rw [ite_eq_right (by simp [e])]
    refine Iff.trans ⟨fun h => h.2 e, fun h => ⟨fun q => absurd e q, fun _ => h⟩⟩ (Iff.trans ?_ withS_bind.symm)
    cases hf : N.frame s with
    | true =>
      rw [ite_eq_left rfl, bind_bind]
      refine Iff.trans ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩ (ask_iff fun g s => ?_)
      rw [pure_bind_iff]; dsimp only; rw [bind_bind, ite_bind]
      refine Iff.trans ?_ (if_iff (A := K g l s) (B := Ask (N.locals s) y fun l s => K g l s) ?_ ?_)
      · simp
      · rw [pure_bind_iff, pure_bind_iff]; exact h _ _ _
      · rw [ite_eq_left rfl]; refine ask_iff fun l s => ?_; rw [pure_bind_iff]; exact h _ _ _
    | false =>
      rw [ite_eq_right (by simp), bind_bind]
      refine Iff.trans ⟨fun h => h.2 rfl, fun h => ⟨nofun, fun _ => h⟩⟩ (ask_iff fun r s => ?_)
      cases r with
      | none => dsimp only; rw [bind_bind, ← fail_bind]; simp
      | some g => dsimp only; rw [pure_bind_iff]; dsimp only; rw [bind_bind, ← one]; simp
  · rw [ite_eq_left e, pure_bind_iff]; dsimp only; rw [bind_bind, ← one]; simp [e]
theorem src_law {N : RunEnv O E S} {fn what x cf s} {y : Res E S β} {K : List Nat → Flags → S → Prop} {k : List Nat × Flags → L E S β} (h : ∀ t f s, K t f s ↔ Gives (k (t, f)) s y) :
    Src N fn what x cf s y K ↔ Gives (sourceText N fn what x cf >>= k) s y := by
  unfold Src sourceText; dsimp only; rw [bind_bind]
  have ok : ∀ t f s, ((0 ∈ t → y = (.error (.new "SyntaxError" "source code string cannot contain null bytes"), s)) ∧ (0 ∉ t → K t f s)) ↔
      Gives ((pure (t, f) : L E S (List Nat × Flags)) >>= fun r => (if 0 ∈ r.1 then fail "SyntaxError" "source code string cannot contain null bytes" else pure r) >>= k) s y := fun t f s => by
    rw [pure_bind_iff]; dsimp only; rw [ite_bind]; exact if_iff fail_bind ((h t f s).trans pure_bind_iff.symm)
  cases hc : N.chars x with
  | str l => dsimp only; rw [bind_bind, ← ask_iff fun t s => ok t _ s]; simp; rfl
  | bytes t => dsimp only; rw [← ok]; simp
  | bytearray t => dsimp only; rw [← ok]; simp
  | other =>
    dsimp only; rw [bind_bind]
    refine Iff.trans ⟨fun h => h.2.2 rfl, fun h => ⟨nofun, nofun, fun _ => h⟩⟩ (try_iff (fun _ s => fail_bind) fun t s => ok t cf s)
theorem merge_flags {N : RunEnv O E S} {cf s} : (mergeFlags N cf s).1 = inherit N cf s := by
  unfold mergeFlags inherit
  cases N.frameFlags s with
  | none => simp
  | some co => dsimp only; split
               · rfl
               · rename_i h; simp at h; simp [h]
theorem merge_true {N : RunEnv O E S} {cf s} (h : cf ≠ 0) : (mergeFlags N cf s).2 = true := by
  unfold mergeFlags; cases N.frameFlags s <;> dsimp only <;> (try split) <;> first | rfl | exact decide_eq_true h

/-! ### eval -/
def EvalAt (N : RunEnv O E S) (source g l : O) (s : S) (y : Res E S O) : Prop :=
  (l ≠ N.none ∧ ¬N.isMapping l = true → y = (.error (.new "TypeError" "locals must be a mapping"), s)) ∧ (¬(l ≠ N.none ∧ ¬N.isMapping l = true) →
  (g ≠ N.none ∧ ¬N.isAnyDict g = true → y = (.error (.new "TypeError" (if N.isMapping g = true then "globals must be a real dict or a frozendict; try eval(expr, {}, mapping)" else "globals must be a dict or a frozendict")), s)) ∧ (¬(g ≠ N.none ∧ ¬N.isAnyDict g = true) →
  Scope N.toEnv g l s y (fun s => y = (.error (.new "TypeError" "eval must be given globals and locals when called without a frame"), s)) fun g l s => Ask (N.ensureBuiltins g s) y fun _ s =>
    (N.isCode source = true → Ask (N.audit "exec" source s) y fun _ s =>
      (0 < N.numFree source → y = (.error (.new "TypeError" "code object passed to eval() may not contain free variables"), s)) ∧ (¬0 < N.numFree source → Out (N.evalCode source g l s) y id)) ∧
    (¬N.isCode source = true → Src N "eval" "string, bytes or code" source 0x100 s y fun t f s =>
      ∀ blanks rest, t = blanks ++ rest → (∀ c ∈ blanks, c = 32 ∨ c = 9) → (∀ c, rest.head? = some c → c ≠ 32 ∧ c ≠ 9) → Out (N.runString rest .eval g l (some (inherit N f s)) s) y id)))
def EvalLaw (f : ∀ {O E S : Type}, RunEnv O E S → [DecidableEq O] → O → Option O → Option O → L E S O) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : RunEnv O E S) source g l s y,
  EvalAt N source (g.getD N.none) (l.getD N.none) s y ↔ Gives (f N source g l) s y
theorem blanks_iff {t : List Nat} {P : List Nat → Prop} : (∀ blanks rest, t = blanks ++ rest → (∀ c ∈ blanks, c = 32 ∨ c = 9) → (∀ c, rest.head? = some c → c ≠ 32 ∧ c ≠ 9) → P rest) ↔ P (t.dropWhile fun c => c == 32 || c == 9) := by
  constructor
  · intro h; refine h (t.takeWhile fun c => c == 32 || c == 9) _ List.takeWhile_append_dropWhile.symm (fun c hc => ?_) fun c hc => ?_
    · simpa using List.all_eq_true.1 List.all_takeWhile c hc
    · have := List.head?_dropWhile_not (fun c => c == 32 || c == 9) t; rw [hc] at this; simpa using this
  · rintro h b r rfl hb hr
    rw [List.dropWhile_append_of_pos (by simpa using hb)] at h
    cases r with
    | nil => exact h
    | cons c r => have := hr c rfl; rwa [List.dropWhile_cons_of_neg (by simp [this])] at h
theorem evalLaw : EvalLaw @eval_ := fun O E S _ N source g l s y => by
  show _ ↔ Gives (eval_ N source g l) s y
  unfold EvalAt eval_; dsimp only
  refine if_iff gives_fail (if_iff gives_fail (scope_law fun g l s => ask_iff fun _ s => ?_))
  refine if_iff (ask_iff fun _ s => if_iff gives_fail out_one) (src_law fun t f s => ?_)
  rw [blanks_iff (P := fun r => Out (N.runString r .eval g l (some (inherit N f s)) s) y id), withS_iff]; dsimp only; rw [merge_flags]; exact out_one

/-! ### exec -/
/-- A closure that a code object with n free variables takes: a tuple, no subclass, of n cells -/
def Closure (N : RunEnv O E S) (n : Nat) (c : Option O) : Prop := ∃ x l, c = some x ∧ N.exactTuple x = some l ∧ l.length = n ∧ ∀ a ∈ l, N.isCell a = true
def ExecAt (N : RunEnv O E S) (source g l : O) (closure : Option O) (s : S) (y : Res E S O) : Prop :=
  Scope N.toEnv g l s y (fun s => y = (.error (.new "SystemError" "globals and locals cannot be NULL"), s)) fun g l s =>
  (¬N.isAnyDict g = true → y = (.error (.new "TypeError" s!"exec() globals must be a dict or a frozendict, not {N.fullName g s}"), s)) ∧ (¬¬N.isAnyDict g = true →
  (¬N.isMapping l = true → y = (.error (.new "TypeError" s!"locals must be a mapping or None, not {String.ofList (cutUtf8 100 (N.tname l s).toList)}"), s)) ∧ (¬¬N.isMapping l = true →
  Ask (N.ensureBuiltins g s) y fun _ s =>
    (N.isCode source = true →
      (N.numFree source = 0 ∧ closure ≠ none → y = (.error (.new "TypeError" "cannot use a closure with this code object"), s)) ∧ (¬(N.numFree source = 0 ∧ closure ≠ none) →
      (N.numFree source ≠ 0 ∧ ¬Closure N (N.numFree source) closure → y = (.error (.new "TypeError" s!"code object requires a closure of exactly length {N.numFree source}"), s)) ∧ (¬(N.numFree source ≠ 0 ∧ ¬Closure N (N.numFree source) closure) →
      Ask (N.audit "exec" source s) y fun _ s => (closure = none → Out (N.evalCode source g l s) y fun _ => N.none) ∧ ∀ c, closure = some c → Out (N.evalCodeEx source g l c s) y fun _ => N.none))) ∧
    (¬N.isCode source = true →
      (closure ≠ none → y = (.error (.new "TypeError" "closure can only be used when source is a code object"), s)) ∧ (¬closure ≠ none →
      Src N "exec" "string, bytes or code" source 0x100 s y fun t f s => Out (N.runString t .file g l (some (inherit N f s)) s) y fun _ => N.none))))
/-- A closure of None is none. -/
def ExecLaw (f : ∀ {O E S : Type}, RunEnv O E S → [DecidableEq O] → O → Option O → Option O → Option O → L E S O) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : RunEnv O E S) source g l s y,
  (ExecAt N source (g.getD N.none) (l.getD N.none) none s y ↔ Gives (f N source g l none) s y) ∧ (ExecAt N source (g.getD N.none) (l.getD N.none) none s y ↔ Gives (f N source g l (some N.none)) s y) ∧
  ∀ c, c ≠ N.none → (ExecAt N source (g.getD N.none) (l.getD N.none) (some c) s y ↔ Gives (f N source g l (some c)) s y)
theorem cells_iff {N : RunEnv O E S} : ∀ {l}, allCells N l = true ↔ ∀ a ∈ l, N.isCell a = true
  | [] => by simp [allCells]
  | c :: l => by unfold allCells; split
                 · rename_i h; simp [h]
                 · rename_i h; rw [cells_iff]; simp at h; simp [h]
theorem closure_iff {N : RunEnv O E S} {n c} : Closure N n c ↔ closureOk N n c = true := by
  unfold Closure closureOk
  cases c with
  | none => simp
  | some c => cases h : N.exactTuple c with
    | none => simp [h]
    | some l => simp [h, cells_iff]
theorem src_flags {N : RunEnv O E S} {fn what x cf s} {y : Res E S β} {K K' : List Nat → Flags → S → Prop} (hc : cf ≠ 0) (h : ∀ t f s, f ≠ 0 → (K t f s ↔ K' t f s)) : Src N fn what x cf s y K ↔ Src N fn what x cf s y K' := by
  have h2 : cf ||| (0x800 : Flags) ≠ 0 := fun e => hc ((BitVec.or_eq_zero_iff.1 e).1)
  unfold Src; dsimp only
  refine and_congr (forall_congr' fun l => imp_congr Iff.rfl ?_) (and_congr (forall_congr' fun l => imp_congr Iff.rfl (and_congr Iff.rfl (imp_congr Iff.rfl (h _ _ _ hc)))) (imp_congr Iff.rfl ?_))
  · unfold Ask; split
    · exact Iff.rfl
    · exact and_congr Iff.rfl (imp_congr Iff.rfl (h _ _ _ h2))
  · unfold Try; split
    · exact Iff.rfl
    · exact and_congr Iff.rfl (imp_congr Iff.rfl (h _ _ _ hc))
theorem exec_iff [DecidableEq O] {N : RunEnv O E S} {source} {g l c : Option O} {s y} : ExecAt N source (g.getD N.none) (l.getD N.none) (if c = some N.none then none else c) s y ↔ Gives (exec_ N source g l c) s y := by
  unfold ExecAt exec_
  refine scope_law fun g l s => ?_
  dsimp only
  refine if_iff (gives_failS (m := fun s => s!"exec() globals must be a dict or a frozendict, not {N.fullName g s}")) (if_iff (gives_failS (m := fun s => s!"locals must be a mapping or None, not {String.ofList (cutUtf8 100 (N.tname l s).toList)}")) (ask_iff fun _ s => ?_))
  generalize (if c = some N.none then none else c) = c
  rw [closure_iff]
  refine if_iff (if_iff gives_fail (if_iff gives_fail (ask_iff fun _ s => ?_))) (if_iff gives_fail ?_)
  · cases c with
    | none => dsimp only; rw [← out_bind]; simp
    | some c => dsimp only; rw [← out_bind]; simp
  · refine (src_flags (K' := fun t f s => Gives (withS fun s => do
      let m := mergeFlags N f s
      let _ ← (if m.2 = true then op (N.runString t .file g l (some m.1)) else op (N.runString t .file g l none))
      return N.none) s y) (by decide) fun t f s hf => ?_).trans (src_law fun t f s => Iff.rfl)
    rw [withS_iff]; dsimp only; rw [ite_eq_left (merge_true hf), merge_flags]; exact out_bind
theorem execLaw : ExecLaw @exec_ := fun O E S _ N source g l s y =>
  ⟨by have := exec_iff (N := N) (source := source) (g := g) (l := l) (c := none) (s := s) (y := y); rwa [ite_eq_right (by simp)] at this,
   by have := exec_iff (N := N) (source := source) (g := g) (l := l) (c := some N.none) (s := s) (y := y); rwa [ite_eq_left rfl] at this,
   fun c hc => by have := exec_iff (N := N) (source := source) (g := g) (l := l) (c := some c) (s := s) (y := y); rwa [ite_eq_right (by simpa using hc)] at this⟩

/-! ### compile -/
/-- The mode, with the ONLY_AST flag for the texts and for 'func_type' -/
def Mode (mode : String) (ast : Prop) (s : S) (y : Res E S β) (K : Start → Prop) : Prop :=
  (mode = "exec" → K .file) ∧ (mode = "eval" → K .eval) ∧ (mode = "single" → K .single) ∧
  (mode = "func_type" → (ast → K .funcType) ∧ (¬ast → y = (.error (.new "ValueError" "compile() mode 'func_type' requires flag PyCF_ONLY_AST"), s))) ∧
  (mode ∉ ["exec", "eval", "single", "func_type"] → (ast → y = (.error (.new "ValueError" "compile() mode must be 'exec', 'eval', 'single' or 'func_type'"), s)) ∧ (¬ast → y = (.error (.new "ValueError" "compile() mode must be 'exec', 'eval' or 'single'"), s)))
/-- The bits of flags that compile() knows: the eight of `__future__`, CO_NESTED, and those of PyCF_COMPILE_MASK -/
def knownFlags : Flags := 0x1FEF610
def CompileAt [DecidableEq O] (N : RunEnv O E S) (x file : O) (mode : String) (flags : Flags) (dontInherit : Bool) (optimize : Int) (modname : O) (feature : Int) (s : S) (y : Res E S O) : Prop :=
  let ast := flags &&& 0x400 ≠ 0
  (flags &&& ~~~knownFlags ≠ 0 → y = (.error (.new "ValueError" "compile(): unrecognised flags"), s)) ∧ (¬flags &&& ~~~knownFlags ≠ 0 →
  (optimize < -1 ∨ 2 < optimize → y = (.error (.new "ValueError" "compile(): invalid optimize value"), s)) ∧ (¬(optimize < -1 ∨ 2 < optimize) →
  (modname ≠ N.none ∧ ¬(∃ l, N.chars modname = .str l) → y = (.error (.new "TypeError" s!"compile() argument 'module' must be str or None, not {N.fullName modname s}"), s)) ∧ (¬(modname ≠ N.none ∧ ¬∃ l, N.chars modname = .str l) →
  Mode mode ast s y fun start => ∀ cf version name,
    cf = (if dontInherit = true then flags ||| 0x100 else inherit N (flags ||| 0x100) s) → version = (if 0 ≤ feature ∧ ast then feature else 15) → name = (if modname = N.none then none else some modname) →
    Ask (N.isAst x s) y fun isAst s =>
      (isAst = true → Ask (N.toMod x start s) y fun mod s => Ask (N.validate mod s) y fun _ s =>
        (ast → Ask (N.preprocess mod file cf version optimize (flags &&& 0x8400 == 0x400) name s) y fun _ s => Out (N.ofMod mod s) y id) ∧ (¬ast → Out (N.compileMod mod file cf version optimize name s) y id)) ∧
      (isAst = false → Src N "compile" "string, bytes or AST" x cf s y fun t f s => Out (N.compileString t file start f version optimize name s) y id))))
/-- What is left out: flags 0, dont_inherit False, optimize -1, module None, _feature_version -1 -/
def CompileLaw (f : ∀ {O E S : Type}, RunEnv O E S → [DecidableEq O] → CompileArgs O → L E S O) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : RunEnv O E S) (a : CompileArgs O) s y,
  CompileAt N a.source a.filename a.mode (a.flags.getD 0) (a.dontInherit.getD false) (a.optimize.getD (-1)) (a.modname.getD N.none) (a.feature.getD (-1)) s y ↔ Gives (f N a) s y
theorem mode_iff {mode : String} {flags : Flags} {s} {y : Res E S β} {K : Start → Prop} {k : Start → L E S β} (h : ∀ m, K m ↔ Gives (k m) s y) : Mode mode (flags &&& 0x400 ≠ 0) s y K ↔ Gives (compileMode mode flags >>= k) s y := by
  unfold Mode compileMode
  by_cases h1 : mode = "exec"
  · subst h1; rw [ite_eq_left rfl, pure_bind_iff, ← h]; simp
  rw [ite_eq_right h1]
  by_cases h2 : mode = "eval"
  · subst h2; rw [ite_eq_left rfl, pure_bind_iff, ← h]; simp
  rw [ite_eq_right h2]
  by_cases h3 : mode = "single"
  · subst h3; rw [ite_eq_left rfl, pure_bind_iff, ← h]; simp
  rw [ite_eq_right h3]
  by_cases h4 : mode = "func_type"
  · subst h4; rw [ite_eq_left rfl, ite_bind]
    refine Iff.trans ?_ (if_iff (A := y = (.error (.new "ValueError" "compile() mode 'func_type' requires flag PyCF_ONLY_AST"), s)) (B := K .funcType) fail_bind ((h _).trans pure_bind_iff.symm))
    simp [onlyAst, and_comm]
  rw [ite_eq_right h4, ← fail_bind]
  have hm : mode ∉ ["exec", "eval", "single", "func_type"] := by simp [h1, h2, h3, h4]
  refine Iff.trans ⟨fun h => h.2.2.2.2 hm, fun h => ⟨fun e => absurd e h1, fun e => absurd e h2, fun e => absurd e h3, fun e => absurd e h4, fun _ => h⟩⟩ ?_
  by_cases a : flags &&& 0x400 ≠ 0
  · rw [ite_eq_left (show flags &&& onlyAst ≠ 0 from a)]; exact ⟨fun h => h.1 a, fun h => ⟨fun _ => h, fun q => absurd a q⟩⟩
  · rw [ite_eq_right (show ¬flags &&& onlyAst ≠ 0 from a)]; exact ⟨fun h => h.2 a, fun h => ⟨fun q => absurd q a, fun _ => h⟩⟩
theorem known_eq : futureMask ||| coNested ||| compileMask = knownFlags := by decide
theorem compileLaw : CompileLaw @compile_ := fun O E S _ N a s y => by
  show _ ↔ Gives (compile_ N a) s y
  unfold CompileAt compile_; dsimp only
  rw [known_eq]
  generalize a.flags.getD 0 = flags; generalize a.dontInherit.getD false = di; generalize a.optimize.getD (-1) = opt; generalize a.modname.getD N.none = mo; generalize a.feature.getD (-1) = fe
  refine if_iff gives_fail (if_iff gives_fail ?_)
  rw [show (∃ l, N.chars mo = .str l) ↔ isStr N.toEnv mo = true from isStr_iff.symm]
  refine if_iff (gives_failS (m := fun s => s!"compile() argument 'module' must be str or None, not {N.fullName mo s}")) ?_
  rw [withS_iff]; refine mode_iff fun start => ?_
  refine Iff.trans ⟨fun h => h _ _ _ rfl rfl rfl, fun h => fun _ _ _ e1 e2 e3 => by subst e1; subst e2; subst e3; exact h⟩ ?_
  have cfe : (if di = true then flags ||| sourceIsUtf8 else (mergeFlags N (flags ||| sourceIsUtf8) s).1) = if di = true then flags ||| 0x100 else inherit N (flags ||| 0x100) s := by rw [merge_flags]; rfl
  rw [cfe]
  refine ask_iff fun isa s => ?_
  cases isa with
  | true =>
    rw [ite_eq_left (show true = true from rfl)]
    refine Iff.trans ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩ ?_
    by_cases ha : flags &&& 0x400 = 0
    · rw [ite_eq_right (show ¬flags &&& onlyAst ≠ 0 from fun h => h ha)]
      refine ask_iff fun m s => ask_iff fun _ s => Iff.trans ⟨fun h => h.2 fun q => q ha, fun h => ⟨fun q => absurd ha q, fun _ => h⟩⟩ out_one
    · rw [ite_eq_left (show flags &&& onlyAst ≠ 0 from ha)]
      refine ask_iff fun m s => ask_iff fun _ s => Iff.trans ⟨fun h => h.1 ha, fun h => ⟨fun _ => h, fun q => absurd ha q⟩⟩ (ask_iff fun _ s => out_one)
  | false =>
    rw [ite_eq_right (show ¬false = true by simp)]
    exact Iff.trans ⟨fun h => h.2 rfl, fun h => ⟨nofun, fun _ => h⟩⟩ (src_law fun t f s => out_one)

/-! ### __lazy_import__ -/
def LazyAt (N : RunEnv O E S) (name : O) (locals fromlist : Option O) (level : Int) (g : O) (s : S) (y : Res E S O) : Prop :=
  (¬N.isDict g = true → y = (.error (.new "TypeError" s!"expect dict for globals, got {N.fullName g s}"), s)) ∧ (¬¬N.isDict g = true → Ask (N.getBuiltins g s) y fun b s =>
    (b = none → y = (.error (.new "ValueError" "unable to get builtins for lazy import"), s)) ∧ ∀ b', b = some b' →
      (N.isModule b' = true → Out (N.lazyImport name (N.moduleDict b' s) g (locals.getD g) fromlist level s) y id) ∧ (N.isModule b' = false → Out (N.lazyImport name b' g (locals.getD g) fromlist level s) y id))
def LazyLaw (f : ∀ {O E S : Type}, RunEnv O E S → O → Option O → Option O → Option O → Option Int → L E S O) : Prop := ∀ (O E S : Type) (N : RunEnv O E S) name locals fromlist level s y,
  (∀ g, LazyAt N name locals fromlist (level.getD 0) g s y ↔ Gives (f N name (some g) locals fromlist level) s y) ∧
  (((N.frame s = true → Ask (N.globals s) y fun g s => LazyAt N name locals fromlist (level.getD 0) g s y) ∧ (N.frame s = false → y = (.error (.new "TypeError" "__lazy_import__() missing globals when called without a frame"), s))) ↔ Gives (f N name none locals fromlist level) s y)
theorem lazyLaw : LazyLaw @lazyImport_ := fun O E S N name locals fromlist level s y => by
  have main : ∀ g s, LazyAt N name locals fromlist (level.getD 0) g s y ↔ Gives (if ¬N.isDict g = true then withS fun s => fail "TypeError" s!"expect dict for globals, got {N.fullName g s}" else do
      match ← op (N.getBuiltins g) with
      | none => fail "ValueError" "unable to get builtins for lazy import"
      | some b => withS fun s => op (N.lazyImport name (if N.isModule b = true then N.moduleDict b s else b) g (locals.getD g) fromlist (level.getD 0))) s y := fun g s => by
    refine if_iff (gives_failS (m := fun s => s!"expect dict for globals, got {N.fullName g s}")) (ask_iff fun b s => ?_)
    refine opt_iff gives_fail fun b => ?_
    rw [withS_iff]; cases N.isModule b
    · rw [ite_eq_right (by simp), ← out_one]; simp
    · rw [ite_eq_left rfl, ← out_one]; simp
  constructor
  · intro g; show _ ↔ Gives (lazyImport_ N name (some g) locals fromlist level) s y; unfold lazyImport_; dsimp only; rw [pure_bind_iff]; exact main g s
  · show _ ↔ Gives (lazyImport_ N name none locals fromlist level) s y; unfold lazyImport_; dsimp only; refine Iff.trans ?_ withS_bind.symm
    cases N.frame s
    · rw [ite_eq_right (by simp), ← fail_bind]; simp
    · rw [ite_eq_left rfl]; exact Iff.trans ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩ (ask_iff fun g s => main g s)

/-! ### __build_class__ -/
/-- The bases from the left: a class stays, and so does another object without `__mro_entries__`; for the others come the members of the tuple that this method gives for all bases. K gets the list, and whether anything was replaced. -/
def Bases (N : RunEnv O E S) (bases : O) (y : Res E S β) (K : Bool → List O → S → Prop) : List O → Bool → List O → S → Prop
  | [], replaced, done, s => K replaced done s
  | b :: l, replaced, done, s =>
    (N.isType b = true → Bases N bases y K l replaced (done ++ [b]) s) ∧ (¬N.isType b = true → Ask (N.optAttr b N.mroEntries s) y fun meth s =>
      (meth = none → Bases N bases y K l replaced (done ++ [b]) s) ∧ ∀ m, meth = some m → Ask (N.call m [bases] [] s) y fun t s =>
        (¬N.isTuple t = true → y = (.error (.new "TypeError" "__mro_entries__ must return a tuple"), s)) ∧ (¬¬N.isTuple t = true → Ask (N.members t s) y fun r s => Bases N bases y K l true (done ++ r) s))
def text200 (N : Env O E S) (r : O) : String := String.ofList (((match N.chars r with | .str l => l | _ => []).take 200).map Char.ofNat)
/-- The class behind the call of its metaclass: the cell of `__class__` has to hold it. -/
def Celled (N : RunEnv O E S) (name cls cell : O) (s : S) (y : Res E S O) : Prop :=
  (N.isType cls = true ∧ N.isCell cell = true →
    (N.cellGet cell s = none → Ask (N.repr name s) y fun a s => Ask (N.repr cls s) y fun b s =>
      y = (.error (.new "RuntimeError" s!"__class__ not set defining {text200 N.toEnv a} as {text200 N.toEnv b}. Was __classcell__ propagated to type.__new__?"), s)) ∧
    ∀ c, N.cellGet cell s = some c → (c ≠ cls → Ask (N.repr c s) y fun z s => Ask (N.repr name s) y fun a s => Ask (N.repr cls s) y fun b s =>
      y = (.error (.new "TypeError" s!"__class__ set to {text200 N.toEnv z} defining {text200 N.toEnv a} as {text200 N.toEnv b}"), s)) ∧ (¬c ≠ cls → y = (.ok cls, s))) ∧
  (¬(N.isType cls = true ∧ N.isCell cell = true) → y = (.ok cls, s))
/-- From the metaclass on: mt, a class or not; orig is there when the bases are others than the written ones. -/
def Made3 (N : RunEnv O E S) (func name bases : O) (orig : Option O) (kw : List (String × O)) (mt : O) (isclass : Bool) (s : S) (y : Res E S O) : Prop :=
  let body := fun ns s =>
    (¬N.isMapping ns = true → y = (.error (.new "TypeError" s!"{if isclass = true then cut200 (N.tname mt s) else "<metaclass>"}.__prepare__() must return a mapping, not {cut200 (N.tname ns s)}"), s)) ∧ (¬¬N.isMapping ns = true →
    Ask (N.runBody func ns s) y fun cell s =>
      let last := fun s => Ask (N.call mt [name, bases, ns] kw s) y fun cls s => Celled N name cls cell s y
      (orig = none → last s) ∧ ∀ o, orig = some o → Ask (N.setOrigBases ns o s) y fun _ s => last s)
  Ask (N.optAttr mt N.prepareName s) y fun p s => (p = none → body (N.mkDict s).1 (N.mkDict s).2) ∧ ∀ p', p = some p' → Ask (N.call p' [name, bases] kw s) y fun ns s => body ns s
/-- The metaclass: the one of the keyword, which counts as it is when it is no class; else the class of the first base, or type; and of classes the most derived one -/
def Meta (N : RunEnv O E S) (said : Option O) (bases : O) (l : List O) (s : S) (y : Res E S β) (K : O → Bool → S → Prop) : Prop :=
  let best := fun m => Ask (N.calcMeta m bases s) y fun w s => K w true s
  (∀ m, said = some m → (N.isType m = true → best m) ∧ (N.isType m = false → K m false s)) ∧ (said = none → (l = [] → best N.typeType) ∧ ∀ b r, l = b :: r → best (N.typeOf b s))
def BuildAt (N : RunEnv O E S) (args : List O) (kw : List (String × O)) (s : S) (y : Res E S O) : Prop :=
  (args.length < 2 → y = (.error (.new "TypeError" "__build_class__: not enough arguments"), s)) ∧ ∀ func name rest, args = func :: name :: rest →
  (¬N.isFunction func = true → y = (.error (.new "TypeError" "__build_class__: func must be a function"), s)) ∧ (¬¬N.isFunction func = true →
  (¬(∃ l, N.chars name = .str l) → y = (.error (.new "TypeError" "__build_class__: name is not a string"), s)) ∧ (¬¬(∃ l, N.chars name = .str l) →
  let orig := (N.mkTuple rest s).1
  let go := fun bases o l s => Meta N (kw.lookup "metaclass") bases l s y fun mt isclass s => Made3 N func name bases o (kw.filter fun p => p.1 ≠ "metaclass") mt isclass s y
  Bases N orig y (fun replaced l s => (replaced = false → go orig none rest s) ∧ (replaced = true → go (N.mkTuple l s).1 (some orig) l (N.mkTuple l s).2)) rest false [] (N.mkTuple rest s).2))
def BuildLaw (f : ∀ {O E S : Type}, RunEnv O E S → [DecidableEq O] → List O → List (String × O) → L E S O) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : RunEnv O E S) args kw s y, BuildAt N args kw s y ↔ Gives (f N args kw) s y
theorem make_iff {f : S → α × S} {k : α → L E S β} {K : α → S → Prop} {s y} (h : ∀ a s, K a s ↔ Gives (k a) s y) : K (f s).1 (f s).2 ↔ Gives (make f >>= k) s y := (ask_iff (f := fun s => (.ok (f s).1, (f s).2)) (s := s) h)
theorem bases_iff {N : RunEnv O E S} {bases} {y : Res E S β} {K : Bool → List O → S → Prop} {k : Option (O × List O) → L E S β} :
    ∀ {l before new replaced done s}, (replaced = true → new = some done) → (replaced = false → new = none ∧ before = done) →
      (replaced = false → ∀ s, K false (done ++ l) s ↔ Gives (k none) s y) → (∀ l s, K true l s ↔ Gives (make (N.mkTuple l) >>= fun r => k (some (r, l))) s y) →
      (Bases N bases y K l replaced done s ↔ Gives (basesLoop N bases l before new >>= k) s y)
  | [], before, new, replaced, done, s, h1, h2, h3, h4 => by
    unfold Bases basesLoop
    cases replaced with
    | false => obtain ⟨rfl, rfl⟩ := h2 rfl; dsimp only; rw [pure_bind_iff, ← h3 rfl, List.append_nil]
    | true => cases h1 rfl; dsimp only; rw [bind_bind, h4]
              refine gives_bind.trans (Iff.trans (exists_congr fun r => and_congr Iff.rfl ?_) gives_bind.symm)
              rcases r with ⟨_ | _, _⟩
              · exact Iff.rfl
              · exact pure_bind_iff.symm
  | b :: l, before, new, replaced, done, s, h1, h2, h3, h4 => by
    unfold Bases basesLoop; rw [ite_bind]
    have keep : ∀ s, Bases N bases y K l replaced (done ++ [b]) s ↔ Gives (basesLoop N bases l (before ++ [b]) (new.map (· ++ [b])) >>= k) s y := fun s =>
      bases_iff (fun h => by rw [h1 h]; rfl) (fun h => by obtain ⟨rfl, rfl⟩ := h2 h; exact ⟨rfl, rfl⟩) (fun q s => by rw [← h3 q s]; simp) h4
    refine if_iff (keep s) ?_
    rw [bind_bind]; refine ask_iff fun meth s => ?_
    cases meth with
    | none => dsimp only; rw [← keep]; simp
    | some m =>
      dsimp only; rw [bind_bind]
      refine Iff.trans ⟨fun h => h.2 m rfl, fun h => ⟨nofun, fun _ e => by cases e; exact h⟩⟩ (ask_iff fun t s => ?_)
      rw [ite_bind]; refine if_iff fail_bind ?_
      rw [bind_bind]; refine ask_iff fun r s => ?_
      have e : new.getD before = done := by
        cases replaced with
        | true => rw [h1 rfl]; rfl
        | false => obtain ⟨rfl, rfl⟩ := h2 rfl; rfl
      rw [e]; exact bases_iff (fun _ => rfl) nofun nofun h4
/-- `bases` itself when nothing is replaced, and else one new tuple -/
def BasesLaw (f : ∀ {O E S : Type}, RunEnv O E S → O → List O → L E S O) : Prop := ∀ (O E S : Type) (N : RunEnv O E S) bases args s y,
  Bases N bases y (fun replaced l s => (replaced = false → y = (.ok bases, s)) ∧ (replaced = true → y = (.ok (N.mkTuple l s).1, (N.mkTuple l s).2))) args false [] s ↔ Gives (f N bases args) s y
theorem basesLaw : BasesLaw @updateBases_ := fun O E S N bases args s y => by
  show _ ↔ Gives (updateBases_ N bases args) s y
  refine bases_iff nofun (fun _ => ⟨rfl, rfl⟩) (fun _ s => ?_) fun l s => ?_
  · exact Iff.trans ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩ gives_pure
  · refine Iff.trans ⟨fun h => h.2 rfl, fun h => ⟨nofun, fun _ => h⟩⟩ ?_
    exact make_iff (f := N.mkTuple l) (s := s) (K := fun b s => y = (.ok b, s)) fun b s => gives_pure
theorem repr_iff {N : Env O E S} {x} {k : String → L E S β} {K : String → S → Prop} {s y} (h : ∀ t s, K t s ↔ Gives (k t) s y) : Ask (N.repr x s) y (fun r s => K (text200 N r) s) ↔ Gives (repr200 N x >>= k) s y := by
  unfold repr200; rw [bind_bind]; exact ask_iff fun r s => (h _ s).trans pure_bind_iff.symm
theorem celled_iff [DecidableEq O] {N : RunEnv O E S} {name cls cell s} {y : Res E S O} : Celled N name cls cell s y ↔ Gives (cellCheck N name cell cls) s y := by
  unfold Celled cellCheck
  refine if_iff ?_ gives_pure
  rw [withS_iff]
  cases N.cellGet cell s with
  | none =>
    dsimp only; refine Iff.trans ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩ ?_
    refine repr_iff (K := fun a s => Ask (N.repr cls s) y fun b s => y = (.error (.new "RuntimeError" s!"__class__ not set defining {a} as {text200 N.toEnv b}. Was __classcell__ propagated to type.__new__?"), s)) fun a s => ?_
    exact repr_iff (K := fun b s => y = (.error (.new "RuntimeError" s!"__class__ not set defining {a} as {b}. Was __classcell__ propagated to type.__new__?"), s)) fun b s => gives_fail
  | some c =>
    dsimp only; refine Iff.trans ⟨fun h => h.2 c rfl, fun h => ⟨nofun, fun _ e => by cases e; exact h⟩⟩ (if_iff ?_ gives_pure)
    refine repr_iff (K := fun z s => Ask (N.repr name s) y fun a s => Ask (N.repr cls s) y fun b s => y = (.error (.new "TypeError" s!"__class__ set to {z} defining {text200 N.toEnv a} as {text200 N.toEnv b}"), s)) fun z s => ?_
    refine repr_iff (K := fun a s => Ask (N.repr cls s) y fun b s => y = (.error (.new "TypeError" s!"__class__ set to {z} defining {a} as {text200 N.toEnv b}"), s)) fun a s => ?_
    exact repr_iff (K := fun b s => y = (.error (.new "TypeError" s!"__class__ set to {z} defining {a} as {b}"), s)) fun b s => gives_fail
theorem meta_iff {N : RunEnv O E S} {said bases l s} {y : Res E S β} {K : O → Bool → S → Prop} {k : O × Bool → L E S β} (h : ∀ m c s, K m c s ↔ Gives (k (m, c)) s y) : Meta N said bases l s y K ↔ Gives (metaOf N said bases l.isEmpty l.head? >>= k) s y := by
  unfold Meta metaOf; dsimp only; rw [bind_bind]
  have best : ∀ m s, Ask (N.calcMeta m bases s) y (fun w s => K w true s) ↔ Gives ((if (m, true).2 = true then (do let w ← op (N.calcMeta (m, true).1 bases); return (w, true)) else return (m, true) : L E S (O × Bool)) >>= k) s y := fun m s => by
    rw [ite_eq_left rfl, bind_bind]; exact ask_iff fun w s => (h _ _ s).trans pure_bind_iff.symm
  cases said with
  | some m =>
    dsimp only; rw [pure_bind_iff]
    cases hm : N.isType m
    · dsimp only; rw [ite_eq_right (by simp), pure_bind_iff, ← h]; simp [hm]
    · rw [← best]; simp [hm]
  | none =>
    dsimp only; refine Iff.trans ?_ withS_bind.symm; rw [pure_bind_iff, ← best]
    cases l <;> simp
theorem made_iff [DecidableEq O] {N : RunEnv O E S} {func name bases orig kw mt c s} {o : O} {b : Bool} {y : Res E S O} (ho : orig = if b = true then some o else none) :
    Made3 N func name bases orig kw mt c s y ↔ Gives (nsOf N name bases kw mt >>= classFrom N func name bases o b kw (mt, c)) s y := by
  unfold Made3 nsOf; dsimp only; rw [bind_bind]
  have body : ∀ ns s, ((¬N.isMapping ns = true → y = (.error (.new "TypeError" s!"{if c = true then cut200 (N.tname mt s) else "<metaclass>"}.__prepare__() must return a mapping, not {cut200 (N.tname ns s)}"), s)) ∧ (¬¬N.isMapping ns = true →
      Ask (N.runBody func ns s) y fun cell s =>
        (orig = none → Ask (N.call mt [name, bases, ns] kw s) y fun cls s => Celled N name cls cell s y) ∧ ∀ o, orig = some o → Ask (N.setOrigBases ns o s) y fun _ s => Ask (N.call mt [name, bases, ns] kw s) y fun cls s => Celled N name cls cell s y)) ↔
      Gives (classFrom N func name bases o b kw (mt, c) ns) s y := fun ns s => by
    unfold classFrom
    refine if_iff (gives_failS (m := fun s => s!"{if c = true then cut200 (N.tname mt s) else "<metaclass>"}.__prepare__() must return a mapping, not {cut200 (N.tname ns s)}")) (ask_iff fun cell s => ?_)
    have last : ∀ s, (Ask (N.call mt [name, bases, ns] kw s) y fun cls s => Celled N name cls cell s y) ↔ Gives (op (N.call mt [name, bases, ns] kw) >>= cellCheck N name cell) s y := fun s => ask_iff fun cls s => celled_iff
    cases b with
    | true => rw [ho, ite_eq_left rfl, ite_eq_left rfl]; exact Iff.trans ⟨fun h => h.2 o rfl, fun h => ⟨nofun, fun _ e => by cases e; exact h⟩⟩ (ask_iff fun _ s => last s)
    | false => rw [ho, ite_eq_right (by simp), ite_eq_right (by simp), pure_bind_iff]; exact Iff.trans ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩ (last s)
  refine ask_iff fun p s => ?_
  cases p with
  | none => dsimp only; exact Iff.trans ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩ (make_iff (f := N.mkDict) (s := s) body)
  | some p => dsimp only; exact Iff.trans ⟨fun h => h.2 p rfl, fun h => ⟨nofun, fun _ e => by cases e; exact h⟩⟩ (ask_iff body)
theorem buildLaw : BuildLaw @buildClass_ := fun O E S _ N args kw s y => by
  show _ ↔ Gives (buildClass_ N args kw) s y
  unfold BuildAt buildClass_
  match args with
  | [] => dsimp only; rw [← gives_fail]; simp
  | [_] => dsimp only; rw [← gives_fail]; simp
  | func :: name :: rest =>
    dsimp only
    refine Iff.trans ⟨fun h => h.2 func name rest rfl, fun h => ⟨fun q => by simp at q; omega, fun _ _ _ e => by cases e; exact h⟩⟩ ?_
    refine if_iff gives_fail ?_
    rw [show (∃ l, N.chars name = .str l) ↔ isStr N.toEnv name = true from isStr_iff.symm]
    refine if_iff gives_fail ?_
    refine make_iff (f := N.mkTuple rest) (s := s) (y := y) (K := fun orig s => Bases N orig y (fun replaced l s =>
      (replaced = false → Meta N (kw.lookup "metaclass") orig rest s y fun mt c s => Made3 N func name orig none (kw.filter fun p => p.1 ≠ "metaclass") mt c s y) ∧
      (replaced = true → Meta N (kw.lookup "metaclass") (N.mkTuple l s).1 l (N.mkTuple l s).2 y fun mt c s' => Made3 N func name (N.mkTuple l s).1 (some orig) (kw.filter fun p => p.1 ≠ "metaclass") mt c s' y)) rest false [] s) fun orig s => ?_
    refine bases_iff nofun (fun _ => ⟨rfl, rfl⟩) (fun _ s => ?_) fun l s => ?_
    · refine Iff.trans ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩ ?_
      exact meta_iff fun mt c s => made_iff (b := false) rfl
    · refine Iff.trans ⟨fun h => h.2 rfl, fun h => ⟨nofun, fun _ => h⟩⟩ ?_
      exact make_iff (f := N.mkTuple l) (s := s) (K := fun b s => Meta N (kw.lookup "metaclass") b l s y fun mt c s => Made3 N func name b (some orig) (kw.filter fun p => p.1 ≠ "metaclass") mt c s y) fun b s => meta_iff fun mt c s => made_iff (b := true) rfl

/-! ### _PyBuiltin_Init -/
/-- The names are stored one behind the other, up to the first exception. -/
def SetAll (set : String → BuiltinObj → Op E S Unit) (y : Res E S β) (K : S → Prop) : List (String × BuiltinObj) → S → Prop
  | [], s => K s
  | (n, o) :: l, s => Ask (set n o s) y fun _ s => SetAll set y K l s
def InitLaw (f : ∀ {O E S : Type}, (BuiltinObj → O) → Op E S O → (O → String → O → Op E S Unit) → Int → L E S O) : Prop :=
  (∀ (O E S : Type) (obj : BuiltinObj → O) create set level (s : S) (y : Res E S O), Ask (create s) y (fun mod s => SetAll (fun n o => set mod n (obj o)) y (fun s => y = (.ok mod, s)) (builtinNames (decide (level = 0))) s) ↔ Gives (f obj create set level) s y) ∧
  ∀ debug, builtinNames debug = [("None", .none), ("Ellipsis", .ellipsis), ("NotImplemented", .notImplemented), ("False", (.bool false)), ("True", (.bool true)), ("bool", (.type "PyBool_Type")), ("memoryview", (.type "PyMemoryView_Type")), ("bytearray", (.type "PyByteArray_Type")), ("bytes", (.type "PyBytes_Type")), ("classmethod", (.type "PyClassMethod_Type")), ("complex", (.type "PyComplex_Type")), ("dict", (.type "PyDict_Type")), ("enumerate", (.type "PyEnum_Type")), ("filter", (.type "PyFilter_Type")), ("float", (.type "PyFloat_Type")), ("frozendict", (.type "PyFrozenDict_Type")), ("frozenset", (.type "PyFrozenSet_Type")), ("property", (.type "PyProperty_Type")), ("int", (.type "PyLong_Type")), ("list", (.type "PyList_Type")), ("map", (.type "PyMap_Type")), ("object", (.type "PyBaseObject_Type")), ("range", (.type "PyRange_Type")), ("reversed", (.type "PyReversed_Type")), ("sentinel", (.type "PySentinel_Type")), ("set", (.type "PySet_Type")), ("slice", (.type "PySlice_Type")), ("staticmethod", (.type "PyStaticMethod_Type")), ("str", (.type "PyUnicode_Type")), ("super", (.type "PySuper_Type")), ("tuple", (.type "PyTuple_Type")), ("type", (.type "PyType_Type")), ("zip", (.type "PyZip_Type")), ("__debug__", .bool debug)]
theorem initLaw : InitLaw @init_ := ⟨fun O E S obj create set level s y => by
  refine ask_iff fun mod s => ?_
  unfold builtinNames
  repeat (refine ask_iff fun _ s => ?_)
  exact gives_pure, fun _ => rfl⟩

/-! ### The laws of the functions as they are -/
def EvalLaws : Prop := EvalLaw @eval_
theorem evalLaws : EvalLaws := evalLaw
def ExecLaws : Prop := ExecLaw @exec_
theorem execLaws : ExecLaws := execLaw
def CompileLaws : Prop := CompileLaw @compile_
theorem compileLaws : CompileLaws := compileLaw
def LazyLaws : Prop := LazyLaw @lazyImport_
theorem lazyLaws : LazyLaws := lazyLaw
def BasesLaws : Prop := BasesLaw @updateBases_
theorem basesLaws : BasesLaws := basesLaw
def BuildLaws : Prop := BuildLaw @buildClass_
theorem buildLaws : BuildLaws := buildLaw
def InitLaws : Prop := InitLaw @init_
theorem initLaws : InitLaws := initLaw
end PyLean.CoreLibs.Blt
