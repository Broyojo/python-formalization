import PyLean.PyIO.Open

/-!
Properties of `_pyio.open` (`PyIO/Open.lean`), for every argument and every scripted
`FileIO`, buffered class, `TextIOWrapper`, `close()` and `warnings.warn`.
-/

namespace PyLean.PyIO

open PyLean

/-- The objects `open` made, newest last, as `result` holds them: `FileIO` once it
returned, then the buffered object once its constructor returned, then the
`TextIOWrapper` once its constructor returned. -/
def newestMade (env : OpenEnv) : List OEv → String → String
  | [], m => m
  | .fileio _ _ _ _ :: t, _ => newestMade env t "FileIO"
  | .buffer cls _ :: t, m => newestMade env t (if env.bufInit.toBool then cls else m)
  | .text _ _ _ _ :: t, m => newestMade env t (if env.textInit.toBool then "TextIOWrapper" else m)
  | _ :: t, m => newestMade env t m

theorem newestMade_append (env : OpenEnv) (l1 l2 : List OEv) (m : String) :
    newestMade env (l1 ++ l2) m = newestMade env l2 (newestMade env l1 m) := by
  induction l1 generalizing m with
  | nil => rfl
  | cons x t ih => cases x <;> simp [newestMade, ih]

@[simp] theorem newestMade_warns (env : OpenEnv) (ws : List (String × String × Int)) (m : String) :
    newestMade env ((ws.map (fun w => BEv.warn w.1 w.2.1 w.2.2)).map BEv.toO) m = m := by
  induction ws <;> simp_all [newestMade, BEv.toO]

@[simp] theorem newestMade_warns' (env : OpenEnv) (ws : List (String × String × Int)) (m : String) :
    newestMade env (ws.map (BEv.toO ∘ fun w => BEv.warn w.1 w.2.1 w.2.2)) m = m := by
  induction ws <;> simp_all [newestMade, BEv.toO]

theorem openBody_made (env : OpenEnv) (a : OpenArgs) (mode : String) (buf : Int)
    (binary creating writing appending updating reading : Bool) :
    let r := openBody env a mode buf binary creating writing appending updating reading
    r.2.2.toBool = false → r.2.1 = newestMade env (r.1.map BEv.toO) "FileIO" := by
  intro r h
  simp only [r, openBody] at h ⊢
  revert h
  (repeat' split) <;> simp_all [newestMade, newestMade_append, Except.toBool, BEv.toO]

/-- `open` leaks nothing and keeps the right exception (:233-272): when it fails, either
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
    ((∀ m, OEv.close m ∉ log) ∧ (env.rawInit.toBool = false ∨ ∀ f rm cf op, OEv.fileio f rm cf op ∉ log)) ∨
    (∃ log0 m, log = log0 ++ [.close m] ∧ (∀ m', OEv.close m' ∉ log0) ∧ m = newestMade env log0 "" ∧
      env.rawInit = .ok () ∧ (∀ e', env.close = .error e' → e = e') ∧
      (env.close = .ok () → ∃ f rawmode b c rd w ap u,
        (openValidate env a).2 = .ok (f, rawmode, b, c, rd, w, ap, u) ∧
        (openBody env a (a.mode.getD "") (a.buffering.getD 0) b c w ap u rd).2.2 = .error e))

theorem newestMade_prefix (env : OpenEnv) (l : List OEv) (m : String)
    (h : ∀ ev ∈ l, ev = .fspath ∨ ∃ msg cat s, ev = .warn msg cat s) : newestMade env l m = m := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    have hx := h x (by simp)
    rcases hx with rfl | ⟨_, _, _, rfl⟩ <;> simp [newestMade] <;> exact ih (fun ev hm => h ev (by simp [hm]))

theorem vlog_safe (l : List VEv) : (∀ m, OEv.close m ∉ l.map VEv.toO) ∧
    (∀ f rm cf op, OEv.fileio f rm cf op ∉ l.map VEv.toO) ∧ newestMade env (l.map VEv.toO) "" = "" := by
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
  rcases hval : openValidate env a with ⟨l1, e | ⟨f, rawmode, b, c, rd, w, ap, u⟩⟩ <;>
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
      · have hsafe : ∀ m', OEv.close m' ∉ l1.map VEv.toO ++ [.fileio f rawmode a.closefd a.opener] ++ l2.map BEv.toO := by
          intro m' hm'
          simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hm'
          rcases hm' with hm' | hm'
          · exact hs1 m' hm'
          · exact blog_safe l2 m' hm'
        have hmade : made = newestMade env (l1.map VEv.toO ++ [.fileio f rawmode a.closefd a.opener] ++ l2.map BEv.toO) "" := by
          rw [hm (by rfl), newestMade_append, newestMade_append, hs3]
          rfl
        rcases hcl : env.close with e' | ⟨⟩ <;> rw [hcl] at h <;> simp only [Prod.mk.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h
        all_goals refine Or.inr ⟨_, made, rfl, hsafe, hmade, rfl, ?_, ?_⟩
        all_goals first
          | (intro e'' he; cases he; rfl)
          | (intro e'' he; cases he)
          | (intro hc; cases hc; done)
          | (intro _; exact ⟨f, rawmode, b, c, rd, w, ap, u, rfl, by rw [hb]⟩)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only []
        intro m hm'
        simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hm'
        rcases hm' with hm' | hm'
        · exact hs1 m hm'
        · exact blog_safe l2 m hm'

