import PyLean.PyIO.Open

/-!
Properties of `_pyio.open` (`PyIO/Open.lean`), for every argument and every scripted
`FileIO`, buffered class, `TextIOWrapper`, `close()` and `warnings.warn`.
-/

namespace PyLean.PyIO

open PyLean

/-- `open`'s mode rules (the docstring, _pyio.py:93-131, and `io.rst`: the characters
of the mode table, each at most once, exactly one of `x`/`r`/`w`/`a`, `t` and `b` not
both, and a binary mode takes no `encoding`, `errors` or `newline`): for arguments of
the right types (a path or fd, a `str` mode, an `int` buffering, `encoding`/`errors`
`None` or a `str`) and a `warnings.warn` that returns, the validation of :193-231 passes
exactly when these hold. -/
def OpenModeSpec : Prop := ∀ (env : OpenEnv) (a : OpenArgs) (mode : String) (buf : Int),
  env.warn = .ok () → a.mode = some mode → a.buffering = some buf →
  a.encoding ≠ .other → a.errors ≠ .other → (∀ r, a.file ≠ .path r) → (∀ c, a.file ≠ .other c) →
  ((openValidate env a).2.toBool = true ↔
    (∀ c ∈ mode.toList, c ∈ ['a', 'x', 'r', 'w', 'b', '+', 't']) ∧ mode.toList.Nodup ∧
    ¬ ('t' ∈ mode.toList ∧ 'b' ∈ mode.toList) ∧
    (['x', 'r', 'w', 'a'].filter (· ∈ mode.toList)).length = 1 ∧
    ('b' ∈ mode.toList → a.encoding = .none ∧ a.errors = .none ∧ a.newline = false))

/-- The objects `open` made, newest last, as `result` holds them: `FileIO` once it
returned, then the buffered object once its constructor returned, then the
`TextIOWrapper` once its constructor returned. -/
def newestMade (env : OpenEnv) : List OEv → String → String
  | [], m => m
  | .fileio _ :: t, _ => newestMade env t "FileIO"
  | .buffer cls _ :: t, m => newestMade env t (if env.bufInit.toBool then cls else m)
  | .text _ _ :: t, m => newestMade env t (if env.textInit.toBool then "TextIOWrapper" else m)
  | _ :: t, m => newestMade env t m

theorem newestMade_append (env : OpenEnv) (l1 l2 : List OEv) (m : String) :
    newestMade env (l1 ++ l2) m = newestMade env l2 (newestMade env l1 m) := by
  induction l1 generalizing m with
  | nil => rfl
  | cons x t ih => cases x <;> simp [newestMade, ih]

@[simp] theorem newestMade_warns (env : OpenEnv) {α : Type} (ws : List α) (m : String) :
    newestMade env ((ws.map (fun _ => BEv.warn)).map BEv.toO) m = m := by
  induction ws <;> simp_all [newestMade, BEv.toO]

@[simp] theorem newestMade_warns' (env : OpenEnv) {α : Type} (ws : List α) (m : String) :
    newestMade env (ws.map (BEv.toO ∘ fun _ => BEv.warn)) m = m := by
  induction ws <;> simp_all [newestMade, BEv.toO]

theorem openBody_made (env : OpenEnv) (a : OpenArgs) (mode : String) (buf : Int)
    (binary creating writing appending updating reading : Bool) :
    let r := openBody env a mode buf binary creating writing appending updating reading
    r.2.2.toBool = false → r.2.1 = newestMade env (r.1.map BEv.toO) "FileIO" := by
  intro r h
  simp only [r, openBody] at h ⊢
  revert h
  (repeat' split) <;> simp_all [newestMade, newestMade_append, Except.toBool, BEv.toO]

/-- `open` leaks nothing and keeps the right exception (:236-273): when it fails, either
it never opened the file (the failure was in the argument checks, and it made no call
but `__fspath__` and `warnings.warn`), or `FileIO` returned and then exactly one
`close()` was called, last, on the newest object made (the `TextIOWrapper` once it
exists, else the buffered object once it exists, else the `FileIO`); an exception from
that `close()` replaces the first, which otherwise propagates unchanged. On success no
`close()` is called. -/
def OpenCleanupSpec : Prop := ∀ (env : OpenEnv) (a : OpenArgs) (log : List OEv) (r : Py OResult),
  pyOpen env a = (log, r) →
  match r with
  | .ok _ => ∀ m, OEv.close m ∉ log
  | .error e =>
    ((∀ m, OEv.close m ∉ log) ∧ (env.rawInit.toBool = false ∨ ∀ rm, OEv.fileio rm ∉ log)) ∨
    (∃ log0 m, log = log0 ++ [.close m] ∧ (∀ m', OEv.close m' ∉ log0) ∧ m = newestMade env log0 "" ∧
      env.rawInit = .ok () ∧ (∀ e', env.close = .error e' → e = e') ∧
      (env.close = .ok () → ∃ rawmode b c rd w ap u,
        (openValidate env a).2 = .ok (rawmode, b, c, rd, w, ap, u) ∧
        (openBody env a (a.mode.getD "") (a.buffering.getD 0) b c w ap u rd).2.2 = .error e))

theorem newestMade_prefix (env : OpenEnv) (l : List OEv) (m : String)
    (h : ∀ ev ∈ l, ev = .fspath ∨ ev = .warn "RuntimeWarning") : newestMade env l m = m := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    have hx := h x (by simp)
    rcases hx with rfl | rfl <;> simp [newestMade] <;> exact ih (fun ev hm => h ev (by simp [hm]))

theorem vlog_safe (l : List VEv) : (∀ m, OEv.close m ∉ l.map VEv.toO) ∧
    (∀ rm, OEv.fileio rm ∉ l.map VEv.toO) ∧ newestMade env (l.map VEv.toO) "" = "" := by
  induction l with
  | nil => simp [newestMade]
  | cons x t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    cases x <;> simp_all [VEv.toO, newestMade]

theorem blog_safe (l : List BEv) : (∀ m, OEv.close m ∉ l.map BEv.toO) := by
  intro m hm
  simp only [List.mem_map] at hm
  obtain ⟨x, -, hx⟩ := hm
  cases x <;> simp [BEv.toO] at hx

theorem openCleanupSpec_proven : OpenCleanupSpec := by
  intro env a log r h
  unfold pyOpen at h
  rcases hval : openValidate env a with ⟨l1, e | ⟨rawmode, b, c, rd, w, ap, u⟩⟩ <;>
    rw [hval] at h <;> simp only [Prod.mk.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨(vlog_safe (env := env) l1).1, Or.inr (vlog_safe (env := env) l1).2.1⟩
  · obtain ⟨hs1, hs2, hs3⟩ := vlog_safe (env := env) l1
    rcases hraw : env.rawInit with e | ⟨⟩ <;> rw [hraw] at h <;> simp only [Prod.mk.injEq] at h
    · obtain ⟨rfl, rfl⟩ := h
      refine Or.inl ⟨?_, Or.inl (by simp [Except.toBool])⟩
      intro m hm
      simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hm
      exact hs1 m hm
    · have hm := openBody_made env a (a.mode.getD "") (a.buffering.getD 0) b c w ap u rd
      rcases hb : openBody env a (a.mode.getD "") (a.buffering.getD 0) b c w ap u rd with ⟨l2, made, r2⟩
      rw [hb] at h hm
      simp only [] at h hm
      rcases r2 with e | v
      · have hsafe : ∀ m', OEv.close m' ∉ l1.map VEv.toO ++ [.fileio rawmode] ++ l2.map BEv.toO := by
          intro m' hm'
          simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hm'
          rcases hm' with hm' | hm'
          · exact hs1 m' hm'
          · exact blog_safe l2 m' hm'
        have hmade : made = newestMade env (l1.map VEv.toO ++ [.fileio rawmode] ++ l2.map BEv.toO) "" := by
          rw [hm (by rfl), newestMade_append, newestMade_append, hs3]
          rfl
        rcases hcl : env.close with e' | ⟨⟩ <;> rw [hcl] at h <;> simp only [Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h
        all_goals refine Or.inr ⟨_, made, rfl, hsafe, hmade, rfl, ?_, ?_⟩
        all_goals first
          | (intro e'' he; cases he; rfl)
          | (intro e'' he; cases he)
          | (intro hc; cases hc; done)
          | (intro _; exact ⟨rawmode, b, c, rd, w, ap, u, rfl, by rw [hb]⟩)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only []
        intro m hm'
        simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hm'
        rcases hm' with hm' | hm'
        · exact hs1 m hm'
        · exact blog_safe l2 m hm'

/-- What `open` returns (the docstring, _pyio.py:171-178: "in text mode ... a
TextIOWrapper. When used to open a file in a binary mode, ... in read binary mode, it
returns a BufferedReader; in write binary and append binary modes, it returns a
BufferedWriter, and in read/write mode, it returns a BufferedRandom", and :111-112
"0 to switch buffering off (only allowed in binary mode)"), and its buffer size and line
buffering (:115-122: "1 to select line buffering (only usable in text mode)", the size
"chosen ... max(min(blocksize, 8 MiB), DEFAULT_BUFFER_SIZE)" for a negative
`buffering`, and line buffering for an interactive file): on success, the class follows
the mode, the size is `buffering` when positive and not 1, the heuristic otherwise, and
line buffering is on exactly when `buffering` is 1 or it is negative and
`_isatty_open_only()` answered true. -/
def OpenResultSpec : Prop := ∀ (env : OpenEnv) (a : OpenArgs) (log : List OEv) (r : OResult),
  pyOpen env a = (log, .ok r) →
  ∃ mode buf, a.mode = some mode ∧ a.buffering = some buf ∧
    let cs := mode.toList
    let size := if buf = 1 ∨ buf < 0 then max (min env.blksize (8192 * 1024)) ioDefaultBufferSize else buf
    let cls := if '+' ∈ cs then "BufferedRandom"
      else if 'x' ∈ cs ∨ 'w' ∈ cs ∨ 'a' ∈ cs then "BufferedWriter" else "BufferedReader"
    let lb := buf = 1 ∨ (buf < 0 ∧ env.isatty = .ok true)
    (r = .raw ↔ ('b' ∈ cs ∧ buf = 0)) ∧
    (∀ c n, r = .buffered c n → 'b' ∈ cs ∧ c = cls ∧ n = size ∧ 0 < n) ∧
    (∀ c n l e, r = .text c n l e → 'b' ∉ cs ∧ c = cls ∧ n = size ∧ 0 < n ∧ (l = true ↔ lb))

end PyLean.PyIO
